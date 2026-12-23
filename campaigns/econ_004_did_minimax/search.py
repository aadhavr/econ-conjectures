#!/usr/bin/env python3
"""
Multi-core CPU LP search for Campaign ECON-004 Conjecture:
Does WorstCaseBias(CS-NT; eps, M) <= WorstCaseBias(BJS; eps, M) ALWAYS hold
for every balanced staggered-adoption panel?

Also maps WorstCaseBias(CS-NYT) vs CS-NT and BJS across the same search space.
"""

from __future__ import annotations

import itertools
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, minimize

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

import oracle as o  # noqa: E402


def fast_worst_case_bias(
    T: int, g: tuple[int, ...], W: np.ndarray, eps: float, M: float
) -> float:
    """Fast tight-tolerance primal LP evaluation for discovery search."""
    D2 = o.second_diff_matrix(T)
    A_ub = np.vstack([D2, -D2])
    b_ub = np.full(2 * (T - 2), M, dtype=np.float64)
    total = 0.0
    for c in range(1, len(g) + 1):
        gc = g[c - 1]
        bounds = [(-eps, eps) if t < gc else (None, None) for t in range(T)]
        res = linprog(
            -W[c, :],
            A_ub=A_ub,
            b_ub=b_ub,
            bounds=bounds,
            method="highs",
            options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
        )
        if not res.success:
            return float("nan")
        total += float(-res.fun)
    return total


def eval_diff_bjs_minus_csnt(
    T: int, g: tuple[int, ...], p_arr: np.ndarray, eps: float, M: float
) -> tuple[float, float, float, float]:
    """Fast float evaluation of (bias_bjs - bias_csnt, bias_csnt, bias_csnyt, bias_bjs)."""
    C = len(g)
    S1 = sum(p_arr[c] * (T - g[c - 1]) for c in range(1, C + 1))
    V = np.zeros((C + 1, T), dtype=np.float64)
    for c in range(1, C + 1):
        V[c, g[c - 1] :] = p_arr[c] / S1

    # CS-NT
    W_nt = np.zeros((C + 1, T), dtype=np.float64)
    for c in range(1, C + 1):
        gc = g[c - 1]
        W_nt[c, gc:] = V[c, gc:]
        W_nt[c, gc - 1] = -np.sum(V[c, gc:])
    W_nt[0, :] = -np.sum(W_nt[1:, :], axis=0)

    # CS-NYT
    W_nyt = np.zeros((C + 1, T), dtype=np.float64)
    for c in range(1, C + 1):
        gc = g[c - 1]
        for t in range(gc, T):
            v = V[c, t]
            W_nyt[c, t] += v
            W_nyt[c, gc - 1] -= v
            nyt = [0] + [cp for cp in range(1, C + 1) if g[cp - 1] > t]
            p_nyt = sum(p_arr[cp] for cp in nyt)
            for cp in nyt:
                sh = p_arr[cp] / p_nyt
                W_nyt[cp, t] -= v * sh
                W_nyt[cp, gc - 1] += v * sh

    # BJS
    n = (C + 1) + (T - 1)
    A = np.zeros((n, n), dtype=np.float64)
    b = np.zeros(n, dtype=np.float64)
    for c in range(C + 1):
        b[c] = np.sum(V[c, :])
    for t in range(1, T):
        b[C + t] = np.sum(V[:, t])
    for t in range(T):
        pc = p_arr[0]
        A[0, 0] += pc
        if t >= 1:
            A[0, C + t] += pc
            A[C + t, 0] += pc
            A[C + t, C + t] += pc
    for c in range(1, C + 1):
        pc = p_arr[c]
        for t in range(g[c - 1]):
            A[c, c] += pc
            if t >= 1:
                A[c, C + t] += pc
                A[C + t, c] += pc
                A[C + t, C + t] += pc
    sol = np.linalg.solve(A, b)
    mu = sol[: C + 1]
    gamma = np.concatenate(([0.0], sol[C + 1 :]))
    W_bjs = V.copy()
    for t in range(T):
        W_bjs[0, t] = -p_arr[0] * (mu[0] + gamma[t])
    for c in range(1, C + 1):
        for t in range(g[c - 1]):
            W_bjs[c, t] = -p_arr[c] * (mu[c] + gamma[t])

    b_nt = fast_worst_case_bias(T, g, W_nt, eps, M)
    b_nyt = fast_worst_case_bias(T, g, W_nyt, eps, M)
    b_bjs = fast_worst_case_bias(T, g, W_bjs, eps, M)
    return b_bjs - b_nt, b_nt, b_nyt, b_bjs


def worker_search_schedule(args: tuple[int, tuple[int, ...], int, int]) -> dict:
    """Search one (T, g) adoption schedule over diverse cohort shares and M/eps ratios."""
    T, g, n_rand, seed = args
    rng = np.random.default_rng(seed)
    C = len(g)
    M_grid = [0.0, 0.01, 0.05, 0.1, 0.25, 0.5, 1.0, 2.0, 4.0, 10.0]

    # Build structured + random share vectors
    share_list: list[np.ndarray] = []
    # Equal shares
    share_list.append(np.full(C + 1, 1.0 / (C + 1)))
    # Corner extremes (very small p0, dominant single cohort, etc.)
    for p0 in (1e-4, 1e-2, 0.05, 0.2, 0.6):
        rem = 1.0 - p0
        # Equal among treated
        p = np.full(C + 1, rem / C)
        p[0] = p0
        share_list.append(p)
        # Skew toward each treated cohort c
        for focus in range(1, C + 1):
            p = np.full(C + 1, rem * 0.02 / max(1, C - 1) if C > 1 else rem)
            p[0] = p0
            if C > 1:
                p[focus] = rem * 0.98
            share_list.append(p)
        # Skew toward early vs late
        if C >= 2:
            w_early = np.geomspace(1.0, 0.02, C)
            p = np.concatenate(([p0], rem * w_early / np.sum(w_early)))
            share_list.append(p)
            w_late = w_early[::-1]
            p = np.concatenate(([p0], rem * w_late / np.sum(w_late)))
            share_list.append(p)

    # Dirichlet random samples across concentrations
    for alpha in (0.15, 0.5, 1.5):
        for _ in range(n_rand):
            p = rng.dirichlet(np.full(C + 1, alpha))
            p = np.maximum(p, 1e-5)
            p /= np.sum(p)
            share_list.append(p)

    min_bjs_minus_nt = float("inf")
    best_bjs_case = None
    min_nyt_minus_nt = float("inf")
    best_nyt_case = None
    n_evals = 0

    for p_arr in share_list:
        for M in M_grid:
            diff, b_nt, b_nyt, b_bjs = eval_diff_bjs_minus_csnt(T, g, p_arr, 1.0, M)
            n_evals += 1
            if diff < min_bjs_minus_nt:
                min_bjs_minus_nt = diff
                best_bjs_case = {
                    "T": T,
                    "g": list(g),
                    "p": [float(x) for x in p_arr],
                    "eps": 1.0,
                    "M": M,
                    "bias_csnt": b_nt,
                    "bias_csnyt": b_nyt,
                    "bias_bjs": b_bjs,
                    "diff_bjs_minus_csnt": diff,
                }
            diff_nyt = b_nyt - b_nt
            if diff_nyt < min_nyt_minus_nt:
                min_nyt_minus_nt = diff_nyt
                best_nyt_case = {
                    "T": T,
                    "g": list(g),
                    "p": [float(x) for x in p_arr],
                    "eps": 1.0,
                    "M": M,
                    "bias_csnt": b_nt,
                    "bias_csnyt": b_nyt,
                    "bias_bjs": b_bjs,
                    "diff_csnyt_minus_csnt": diff_nyt,
                }

    # Local adversarial Nelder-Mead refinement around best_bjs_case to try pushing diff < 0!
    if best_bjs_case is not None:
        p0_init = np.array(best_bjs_case["p"])
        M_init = best_bjs_case["M"]
        # Parameterize via logits z in R^C (with z_0=0) and log(M + 1e-4)
        z0 = np.log(np.maximum(p0_init[1:], 1e-7) / max(p0_init[0], 1e-7))
        x0 = np.concatenate([z0, [np.log(M_init + 1e-4)]])

        def obj(x: np.ndarray) -> float:
            logits = np.concatenate(([0.0], np.clip(x[:C], -14.0, 14.0)))
            logits -= np.max(logits)
            ex = np.exp(logits)
            p_cur = ex / np.sum(ex)
            M_cur = max(0.0, float(np.exp(np.clip(x[C], -10.0, 5.0)) - 1e-4))
            d, _, _, _ = eval_diff_bjs_minus_csnt(T, g, p_cur, 1.0, M_cur)
            return d

        res = minimize(obj, x0, method="Nelder-Mead", options={"maxiter": 300, "xatol": 1e-4, "fatol": 1e-8})
        x_opt = res.x
        logits = np.concatenate(([0.0], np.clip(x_opt[:C], -14.0, 14.0)))
        logits -= np.max(logits)
        ex = np.exp(logits)
        p_opt = ex / np.sum(ex)
        M_opt = max(0.0, float(np.exp(np.clip(x_opt[C], -10.0, 5.0)) - 1e-4))
        diff, b_nt, b_nyt, b_bjs = eval_diff_bjs_minus_csnt(T, g, p_opt, 1.0, M_opt)
        n_evals += res.nfev
        if diff < min_bjs_minus_nt:
            min_bjs_minus_nt = diff
            best_bjs_case = {
                "T": T,
                "g": list(g),
                "p": [float(x) for x in p_opt],
                "eps": 1.0,
                "M": M_opt,
                "bias_csnt": b_nt,
                "bias_csnyt": b_nyt,
                "bias_bjs": b_bjs,
                "diff_bjs_minus_csnt": diff,
            }

    return {
        "T": T,
        "g": list(g),
        "n_evals": n_evals,
        "min_bjs_minus_nt": min_bjs_minus_nt,
        "best_bjs_case": best_bjs_case,
        "min_nyt_minus_nt": min_nyt_minus_nt,
        "best_nyt_case": best_nyt_case,
    }


def main() -> None:
    t0 = time.time()
    # Build comprehensive schedule list
    schedules: list[tuple[int, tuple[int, ...]]] = []
    # Exhaustive for T=3..8 across C=1..min(4, T-2)
    for T in range(3, 9):
        avail = list(range(2, T))
        for C in range(1, min(4, len(avail)) + 1):
            for comb in itertools.combinations(avail, C):
                schedules.append((T, comb))
    # Selected rich schedules for T=9, 10, 12, 15, 20
    extra = [
        (9, (2, 3)), (9, (2, 5)), (9, (2, 8)), (9, (3, 7)), (9, (2, 4, 6)), (9, (2, 3, 4, 5)),
        (10, (2, 3)), (10, (2, 4, 7)), (10, (2, 5, 8)), (10, (2, 3, 5, 8)), (10, (3, 5, 7, 9)),
        (12, (2, 3)), (12, (2, 6, 10)), (12, (2, 4, 6, 8, 10)), (12, (2, 3, 4, 9, 10)),
        (15, (2, 3)), (15, (2, 5, 10)), (15, (2, 4, 7, 11, 14)), (15, (3, 4, 5, 6, 12)),
        (20, (2, 3)), (20, (2, 6, 12, 18)), (20, (2, 3, 4, 15, 18)),
    ]
    schedules.extend(extra)

    n_workers = min(12, os.cpu_count() or 4)
    print(f"Running multi-core LP search over {len(schedules)} adoption schedules on {n_workers} CPU cores...")

    tasks = [(T, g, 8, 10000 + i) for i, (T, g) in enumerate(schedules)]
    results = []
    total_evals = 0
    global_min_bjs = float("inf")
    global_best_bjs = None
    global_min_nyt = float("inf")
    global_best_nyt = None
    counterexamples = []

    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        futs = [ex.submit(worker_search_schedule, t) for t in tasks]
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            total_evals += r["n_evals"]
            if r["min_bjs_minus_nt"] < global_min_bjs:
                global_min_bjs = r["min_bjs_minus_nt"]
                global_best_bjs = r["best_bjs_case"]
            if r["min_nyt_minus_nt"] < global_min_nyt:
                global_min_nyt = r["min_nyt_minus_nt"]
                global_best_nyt = r["best_nyt_case"]
            if r["min_bjs_minus_nt"] < -1e-9:
                counterexamples.append(r["best_bjs_case"])

    elapsed = time.time() - t0
    print(f"Completed {total_evals:,} LP evaluations across {len(schedules)} schedules in {elapsed:.1f}s.")
    print(f"Found {len(counterexamples)} schedule(s) where WorstCaseBias(BJS) < WorstCaseBias(CS-NT)!")
    print("\nGlobal minimum of WorstCaseBias(BJS) - WorstCaseBias(CS-NT):")
    print(json.dumps(global_best_bjs, indent=2))
    print("\nGlobal minimum of WorstCaseBias(CS-NYT) - WorstCaseBias(CS-NT):")
    print(json.dumps(global_best_nyt, indent=2))

    if counterexamples:
        counterexamples.sort(key=lambda d: d["diff_bjs_minus_csnt"])
        print("\nTop 5 counterexamples (BJS strictly beats CS-NT in worst-case bias):")
        for ce in counterexamples[:5]:
            print(
                f"  T={ce['T']}, g={ce['g']}, M={ce['M']:.4f}, "
                f"CS-NT={ce['bias_csnt']:.6f}, BJS={ce['bias_bjs']:.6f}, "
                f"diff={ce['diff_bjs_minus_csnt']:.6f}, p={[round(x, 4) for x in ce['p']]}"
            )

    out_path = SCRIPT_DIR / "search_results.json"
    out_path.write_text(
        json.dumps(
            {
                "n_schedules": len(schedules),
                "total_lp_evals": total_evals,
                "elapsed_sec": elapsed,
                "n_counterexample_schedules": len(counterexamples),
                "global_best_bjs_minus_csnt": global_best_bjs,
                "global_best_csnyt_minus_csnt": global_best_nyt,
                "top_counterexamples": counterexamples[:20],
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nSaved search summary to {out_path}")


if __name__ == "__main__":
    main()
