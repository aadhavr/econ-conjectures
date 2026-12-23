#!/usr/bin/env python3
"""
Self-Contained Exact-Rational & Numerical Verification Runner for Campaign ECON-004.

Safe under `python -O` (uses explicit RuntimeError checks instead of `assert`),
computes `exact_rational_verified` and `overall_status` dynamically from actual
check outcomes, and emits a 100% deterministic, byte-for-byte reproducible
campaigns/econ_004_did_minimax/verification.json (runtime printed to stdout only).

Certifies:
- SHA-256 hashes of SPEC.md, oracle.py, and fig_econ_004_showdown.png
- Admissibility & BLUE/Minimax-Bias checks (<1e-11 float + exact 0 in Fraction)
- Theorem 1 spot checks (C=1: Minimax-Bias < CS-NT < BJS in exact Fraction)
- Theorem 2 exact-rational C=3 counterexample certificates + exact cohort-by-cohort
  M=0 decompositions for Witnesses 1A & 2A + B2 non-positive BJS later-cohort example
- Strict one-sided saddle-point verification (0 <= mse_upper - mse_lower < 1e-8)
  on Showcase Panels (a), (b), (c) AND all 52 plotted points (incl. 9 canonical nodes)
  of the 3-regime RMSE frontier
- Pinned delta_{c, g_c - 1} = 0 vs. symmetric |delta_pre| <= eps sensitivity checks
  (bias orderings, 1B/2B sign reversal at stated M, pinned Panel (b) RMSE & crossovers)
"""

from __future__ import annotations

import hashlib
import json
import sys
import time
import warnings
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

import oracle as o  # noqa: E402


def require(condition: bool, message: str) -> None:
    """Assertion replacement that cannot be stripped by `python -O`."""
    if not condition:
        raise RuntimeError(f"Verification failure: {message}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_counterexample_exact(
    label: str,
    T: int,
    g: tuple[int, ...],
    p_frac: tuple[Fraction, ...],
    eps_frac: Fraction,
    M_frac: Fraction,
    compare_est: str = "BJS",
) -> dict[str, Any]:
    """Certify in 100% exact Fraction arithmetic that WorstCaseBias(compare_est) < WorstCaseBias(CS-NT)."""
    panel = o.PanelSpec(T=T, g=g, p=p_frac)
    W_nt = o.weights_cs_nt_exact(panel)
    if compare_est == "BJS":
        W_cmp = o.weights_bjs_exact(panel)
    elif compare_est == "CS-NYT":
        W_cmp = o.weights_cs_nyt_exact(panel)
    else:
        raise ValueError(f"Unknown compare_est={compare_est}")

    adm_nt = o.check_admissibility_exact(panel, W_nt)
    adm_cmp = o.check_admissibility_exact(panel, W_cmp)
    require(adm_nt["passed"] and adm_cmp["passed"], f"{label}: exact admissibility failed")

    W_nt_f = np.array([[float(x) for x in row] for row in W_nt], dtype=np.float64)
    W_cmp_f = np.array([[float(x) for x in row] for row in W_cmp], dtype=np.float64)
    adm_nt_f = o.check_admissibility_float(panel, W_nt_f)
    adm_cmp_f = o.check_admissibility_float(panel, W_cmp_f)
    require(adm_nt_f["passed"] and adm_cmp_f["passed"], f"{label}: float admissibility failed")

    cert_nt = o.exact_rational_bias_certificate(panel, W_nt, eps_frac, M_frac)
    cert_cmp = o.exact_rational_bias_certificate(panel, W_cmp, eps_frac, M_frac)
    require(cert_nt["passed"] and cert_cmp["passed"], f"{label}: exact bias cert failed")

    b_nt = cert_nt["primal_obj"]
    b_cmp = cert_cmp["primal_obj"]
    diff = b_cmp - b_nt
    rel_diff_pct = float(diff / b_nt) * 100.0
    strict_less = bool(b_cmp < b_nt)
    require(
        strict_less,
        f"{label}: expected {compare_est} < CS-NT, got {float(b_cmp)} vs {float(b_nt)}",
    )

    exact_ok = bool(
        adm_nt["passed"]
        and adm_cmp["passed"]
        and cert_nt["passed"]
        and cert_cmp["passed"]
        and cert_nt["strong_duality_ok"]
        and cert_cmp["strong_duality_ok"]
        and strict_less
    )
    all_ok = bool(exact_ok and adm_nt_f["passed"] and adm_cmp_f["passed"])

    return {
        "label": label,
        "C": panel.C,
        "T": T,
        "g": list(g),
        "p_exact": [str(x) for x in p_frac],
        "p0_float": float(p_frac[0]),
        "max_share_float": max(float(x) for x in p_frac),
        "eps_exact": str(eps_frac),
        "M_exact": str(M_frac),
        "M_over_eps_float": float(M_frac / eps_frac) if eps_frac > 0 else None,
        "compare_estimator": compare_est,
        "cs_nt_bias_exact": str(b_nt),
        "cs_nt_bias_float": float(b_nt),
        "cmp_bias_exact": str(b_cmp),
        "cmp_bias_float": float(b_cmp),
        "diff_exact_float": float(diff),
        "rel_diff_pct": rel_diff_pct,
        "exact_strict_inequality_holds": strict_less,
        "cs_nt_strong_duality_exact": bool(cert_nt["strong_duality_ok"]),
        "cmp_strong_duality_exact": bool(cert_cmp["strong_duality_ok"]),
        "exact_rational_ok": exact_ok,
        "passed": all_ok,
    }


def verify_witness_cohort_decompositions(
    counterexamples: list[dict[str, Any]],
) -> dict[str, Any]:
    """
    Exact-Fraction verification of the M=0 cohort-by-cohort bias decomposition
    for Witnesses 1A and 2A (resolving B3) plus the staggered BJS all-non-positive
    later-cohort pre-weight example (resolving B2).
    """
    specs = [
        (
            "witness_1a_T80",
            o.PanelSpec(
                80,
                (2, 5, 14),
                (Fraction(1, 10000), Fraction(7300, 10000), Fraction(1350, 10000), Fraction(1349, 10000)),
            ),
            Fraction(counterexamples[0]["cs_nt_bias_exact"]),
            Fraction(counterexamples[0]["cmp_bias_exact"]),
        ),
        (
            "witness_2a_T200",
            o.PanelSpec(
                200,
                (2, 8, 25),
                (Fraction(1, 100), Fraction(78, 100), Fraction(11, 100), Fraction(10, 100)),
            ),
            Fraction(counterexamples[2]["cs_nt_bias_exact"]),
            Fraction(counterexamples[2]["cmp_bias_exact"]),
        ),
    ]

    decomps: dict[str, Any] = {}
    all_exact_ok = True
    for key, panel, expected_nt, expected_bjs in specs:
        W_nt = o.weights_cs_nt_exact(panel)
        W_bjs = o.weights_bjs_exact(panel)
        V = o.target_weights_exact(panel)
        cohorts: list[dict[str, Any]] = []
        sum_nt = Fraction(0)
        sum_bjs = Fraction(0)
        for c in range(1, panel.C + 1):
            gc = panel.g[c - 1]
            nt_c = Fraction(2, gc - 1) * abs(sum(W_nt[c][t] * t for t in range(panel.T)))
            bjs_c = Fraction(2, gc - 1) * abs(sum(W_bjs[c][t] * t for t in range(panel.T)))
            diff_c = bjs_c - nt_c
            sum_nt += nt_c
            sum_bjs += bjs_c
            n_pos = sum(1 for t in range(gc) if W_bjs[c][t] > 0)
            cohorts.append({
                "cohort": c,
                "g_c": gc,
                "cs_nt_bias_exact": str(nt_c),
                "cs_nt_bias_float": float(nt_c),
                "bjs_bias_exact": str(bjs_c),
                "bjs_bias_float": float(bjs_c),
                "bjs_minus_csnt_exact": str(diff_c),
                "bjs_minus_csnt_float": float(diff_c),
                "bjs_num_positive_pre_weights": n_pos,
            })

        v1_sum = sum(V[1][t] for t in range(panel.g[0], panel.T))
        c1_penalty = Fraction(cohorts[0]["bjs_minus_csnt_exact"])
        c23_gain = sum(Fraction(cohorts[idx]["bjs_minus_csnt_exact"]) for idx in range(1, panel.C))
        net_diff = c1_penalty + c23_gain

        sum_match = bool(
            sum_nt == expected_nt
            and sum_bjs == expected_bjs
            and c1_penalty == v1_sum
            and net_diff == (expected_bjs - expected_nt)
            and net_diff < 0
        )
        require(sum_match, f"Exact cohort decomposition check failed for {key}")
        all_exact_ok = bool(all_exact_ok and sum_match)
        decomps[key] = {
            "cohorts": cohorts,
            "cohort_1_penalty_exact": str(c1_penalty),
            "cohort_1_penalty_float": float(c1_penalty),
            "later_cohorts_gain_exact": str(c23_gain),
            "later_cohorts_gain_float": float(c23_gain),
            "net_diff_exact": str(net_diff),
            "net_diff_float": float(net_diff),
            "exact_sum_matches_certificate": sum_match,
        }

    # Verify B2 example: staggered panel where BJS has all strictly negative pre-weights on cohort 2
    p_b2 = o.PanelSpec(6, (2, 4), (Fraction(49, 100), Fraction(1, 100), Fraction(50, 100)))
    W_bjs_b2 = o.weights_bjs_exact(p_b2)
    c2_pre = [W_bjs_b2[2][t] for t in range(4)]
    b2_all_neg = all(x < 0 for x in c2_pre)
    require(b2_all_neg, "B2 non-positive later-cohort example check failed")
    all_exact_ok = bool(all_exact_ok and b2_all_neg)

    return {
        "witness_decompositions_m0": decomps,
        "staggered_nonpos_bjs_later_cohort_example": {
            "T": 6,
            "g": [2, 4],
            "p_exact": ["49/100", "1/100", "1/2"],
            "cohort_2_bjs_pre_weights_exact": [str(x) for x in c2_pre],
            "all_strictly_negative": b2_all_neg,
        },
        "exact_rational_ok": all_exact_ok,
        "passed": all_exact_ok,
    }


def verify_showcase_panel(
    label: str,
    T: int,
    g: tuple[int, ...],
    p_frac: tuple[Fraction, ...],
    eps_frac: Fraction,
    M_frac: Fraction,
    sigma: float,
    expect_sign_flip: bool = False,
) -> dict[str, Any]:
    panel = o.PanelSpec(T=T, g=g, p=p_frac)
    require(min(float(x) for x in p_frac) >= 0.05 - 1e-12, f"{label}: min share < 0.05")

    res = o.evaluate_all_estimators(panel, float(eps_frac), float(M_frac), sigma)
    opt_gap = float(res["Minimax-MSE"]["optimality_gap"])
    one_sided_ok = bool(0.0 <= opt_gap < 1e-8)
    require(
        one_sided_ok,
        f"{label}: Minimax-MSE one-sided gap failed (expected 0 <= gap < 1e-8, got {opt_gap:.3e})",
    )

    est_exact_fns = {
        "CS-NT": o.weights_cs_nt_exact,
        "CS-NYT": o.weights_cs_nyt_exact,
        "BJS": o.weights_bjs_exact,
        "Minimax-Bias": o.weights_minimax_bias_exact,
    }
    exact_info: dict[str, Any] = {}
    exact_W: dict[str, list[list[Fraction]]] = {}
    bjs_delta_ex: list[list[Fraction]] = []
    exact_checks_ok = True

    for name, fn in est_exact_fns.items():
        Wx = fn(panel)
        exact_W[name] = Wx
        adm_ex = o.check_admissibility_exact(panel, Wx)
        require(adm_ex["passed"], f"{label}/{name}: exact admissibility failed")
        cert = o.exact_rational_bias_certificate(panel, Wx, eps_frac, M_frac)
        require(cert["passed"], f"{label}/{name}: exact bias cert failed")
        var_ex = o.variance_exact(panel, Wx)
        lp_err = abs(res[name]["bias"] - float(cert["primal_obj"]))
        require(lp_err < 1e-9, f"{label}/{name}: float LP bias mismatch ({lp_err:.3e})")
        if name == "BJS":
            bjs_delta_ex = cert["delta"]
        exact_checks_ok = bool(exact_checks_ok and adm_ex["passed"] and cert["passed"])
        exact_info[name] = {
            "certification_mode": "exact_rational_fraction",
            "exact_bias": str(cert["primal_obj"]),
            "bias_float": float(cert["primal_obj"]),
            "exact_var": str(var_ex),
            "var_float": float(var_ex),
            "sd_float": sigma * float(np.sqrt(float(var_ex))),
            "rmse_float": float(res[name]["rmse"]),
            "strong_duality_exact": bool(cert["strong_duality_ok"]),
        }

    # Check exact adversary evaluation (true ATT = +1 under -delta*_BJS)
    d_adv_ex = [[-x for x in row] for row in bjs_delta_ex]
    d_adv_f = np.array([[float(x) for x in row] for row in d_adv_ex], dtype=np.float64)
    for t in range(T):
        require(d_adv_ex[0][t] == Fraction(0), f"{label}: non-zero never-treated adversary")
    for c in range(1, panel.C + 1):
        for t in range(panel.g[c - 1]):
            require(abs(d_adv_ex[c][t]) <= eps_frac, f"{label}: adversary violates pre-bound")
        for t in range(1, T - 1):
            require(
                abs(d_adv_ex[c][t + 1] - 2 * d_adv_ex[c][t] + d_adv_ex[c][t - 1]) <= M_frac,
                f"{label}: adversary violates smoothness bound",
            )

    adv_ests_exact: dict[str, Any] = {}
    for name in ("CS-NT", "CS-NYT", "BJS", "Minimax-Bias"):
        Wx = exact_W[name]
        b_ex = sum(Wx[c][t] * d_adv_ex[c][t] for c in range(panel.C + 1) for t in range(T))
        est_ex = Fraction(1) + b_ex
        adv_ests_exact[name] = {
            "certification_mode": "exact_rational_fraction",
            "exact": str(est_ex),
            "float": float(est_ex),
        }
    est_mm = 1.0 + float(np.sum(res["Minimax-MSE"]["W"] * d_adv_f))
    sd_mm = sigma * float(np.sqrt(res["Minimax-MSE"]["var"]))
    adv_ests_float = {
        "Minimax-MSE": {
            "certification_mode": "float64_saddle_point",
            "expected_estimate_float": est_mm,
            "sampling_sd_float": sd_mm,
        }
    }

    if expect_sign_flip:
        require(Fraction(adv_ests_exact["BJS"]["exact"]) < 0, f"{label}: expected BJS < 0")
        require(Fraction(adv_ests_exact["CS-NT"]["exact"]) < 0, f"{label}: expected CS-NT < 0")
        require(Fraction(adv_ests_exact["CS-NYT"]["exact"]) < 0, f"{label}: expected CS-NYT < 0")
        require(est_mm > 0.0, f"{label}: expected Minimax-MSE expected estimate > 0")

    mm_adm_ok = bool(res["Minimax-MSE"]["admissibility"]["passed"])
    require(mm_adm_ok, f"{label}: Minimax-MSE admissibility failed")

    return {
        "label": label,
        "T": T,
        "g": list(g),
        "p_exact": [str(x) for x in p_frac],
        "min_share": min(float(x) for x in p_frac),
        "eps_exact": str(eps_frac),
        "M_exact": str(M_frac),
        "sigma": sigma,
        "estimators_exact": exact_info,
        "minimax_mse": {
            "certification_mode": "float64_saddle_point",
            "bias_float": float(res["Minimax-MSE"]["bias"]),
            "var_float": float(res["Minimax-MSE"]["var"]),
            "sd_float": sd_mm,
            "rmse_float": float(res["Minimax-MSE"]["rmse"]),
            "mse_lower_bound": float(res["Minimax-MSE"]["mse_lower_bound"]),
            "optimality_gap": opt_gap,
            "one_sided_gap_lt_1e8": one_sided_ok,
            "admissibility_passed": mm_adm_ok,
        },
        "ratios": {
            "csnt_over_bjs_rmse": float(res["CS-NT"]["rmse"] / res["BJS"]["rmse"]),
            "bjs_over_csnt_rmse": float(res["BJS"]["rmse"] / res["CS-NT"]["rmse"]),
            "bjs_over_mm_mse_rmse": float(res["BJS"]["rmse"] / res["Minimax-MSE"]["rmse"]),
        },
        "max_abs_post_adversary_drift": float(np.max(np.abs(d_adv_f))),
        "true_att_plus1_under_neg_bjs_adversary_exact": adv_ests_exact,
        "true_att_plus1_under_neg_bjs_adversary_float": adv_ests_float,
        "exact_rational_ok": exact_checks_ok,
        "passed": bool(exact_checks_ok and one_sided_ok and mm_adm_ok),
    }


def frontier_sigma_grids(
    fixed_exact: dict[str, dict[str, Any]]
) -> tuple[list[float], list[float], float, float]:
    """Return (canonical_9_sigmas, dense_52_plotted_sigmas, sig_nt_nyt, sig_nyt_bjs)."""
    b_nt = fixed_exact["CS-NT"]["bias_float"]
    b_nyt = fixed_exact["CS-NYT"]["bias_float"]
    b_bjs = fixed_exact["BJS"]["bias_float"]
    v_nt = fixed_exact["CS-NT"]["var_float"]
    v_nyt = fixed_exact["CS-NYT"]["var_float"]
    v_bjs = fixed_exact["BJS"]["var_float"]
    sig_nt_nyt = float(np.sqrt((b_nyt ** 2 - b_nt ** 2) / (v_nt - v_nyt)))
    sig_nyt_bjs = float(np.sqrt((b_bjs ** 2 - b_nyt ** 2) / (v_nyt - v_bjs)))
    canonical = [0.01, 0.02, 0.05, 0.08, 0.12, 0.18, 0.25, 0.35, 0.50]
    dense = sorted(
        set(
            [round(float(s), 4) for s in np.linspace(0.01, 0.50, 50)]
            + canonical
            + [round(sig_nt_nyt, 5), round(sig_nyt_bjs, 5)]
        )
    )
    return canonical, dense, sig_nt_nyt, sig_nyt_bjs


def verify_rmse_frontier() -> dict[str, Any]:
    """Certify all 52 plotted points (including the 9 canonical nodes) of the 3-regime RMSE frontier."""
    panel = o.PanelSpec(
        T=12,
        g=(4, 7, 10),
        p=(Fraction(3, 20), Fraction(7, 20), Fraction(5, 20), Fraction(5, 20)),
    )
    eps_f, M_f = Fraction(1, 20), Fraction(1, 50)
    eps, M = float(eps_f), float(M_f)

    # Exact-rational baseline biases & variances for fixed estimators on the frontier panel
    fixed_exact: dict[str, Any] = {}
    exact_ok = True
    for name, fn in (
        ("CS-NT", o.weights_cs_nt_exact),
        ("CS-NYT", o.weights_cs_nyt_exact),
        ("BJS", o.weights_bjs_exact),
        ("Minimax-Bias", o.weights_minimax_bias_exact),
    ):
        Wx = fn(panel)
        adm = o.check_admissibility_exact(panel, Wx)
        cert = o.exact_rational_bias_certificate(panel, Wx, eps_f, M_f)
        var_ex = o.variance_exact(panel, Wx)
        require(adm["passed"] and cert["passed"], f"Frontier/{name}: exact check failed")
        exact_ok = bool(exact_ok and adm["passed"] and cert["passed"])
        fixed_exact[name] = {
            "exact_bias": str(cert["primal_obj"]),
            "bias_float": float(cert["primal_obj"]),
            "exact_var": str(var_ex),
            "var_float": float(var_ex),
        }

    canonical_sigmas, dense_sigmas, sig_nt_nyt, sig_nyt_bjs = frontier_sigma_grids(fixed_exact)
    require(len(dense_sigmas) == 52, f"Expected 52 dense frontier points, got {len(dense_sigmas)}")

    canonical_set = set(canonical_sigmas)
    canonical_points: list[dict[str, Any]] = []
    dense_gaps: list[dict[str, Any]] = []
    all_gaps_ok = True
    max_gap = 0.0
    min_gap = float("inf")

    for sigma in dense_sigmas:
        res = o.evaluate_all_estimators(panel, eps, M, sigma)
        gap = float(res["Minimax-MSE"]["optimality_gap"])
        gap_ok = bool(0.0 <= gap < 1e-8)
        adm_ok = bool(res["Minimax-MSE"]["admissibility"]["passed"])
        require(
            gap_ok and adm_ok,
            f"Frontier sigma={sigma}: certification failed (gap={gap:.3e}, adm={adm_ok})",
        )
        all_gaps_ok = bool(all_gaps_ok and gap_ok and adm_ok)
        max_gap = max(max_gap, gap)
        min_gap = min(min_gap, gap)
        dense_gaps.append({
            "sigma": sigma,
            "rmse_mm_mse": float(res["Minimax-MSE"]["rmse"]),
            "optimality_gap": gap,
            "one_sided_gap_lt_1e8": gap_ok,
        })
        if sigma in canonical_set:
            best_std = min(("CS-NT", "CS-NYT", "BJS"), key=lambda k: res[k]["rmse"])
            savings_pct = 100.0 * (1.0 - res["Minimax-MSE"]["rmse"] / res[best_std]["rmse"])
            canonical_points.append({
                "sigma": sigma,
                "rmse_csnt": float(res["CS-NT"]["rmse"]),
                "rmse_csnyt": float(res["CS-NYT"]["rmse"]),
                "rmse_bjs": float(res["BJS"]["rmse"]),
                "rmse_mm_bias": float(res["Minimax-Bias"]["rmse"]),
                "rmse_mm_mse": float(res["Minimax-MSE"]["rmse"]),
                "mse_lower_bound": float(res["Minimax-MSE"]["mse_lower_bound"]),
                "optimality_gap": gap,
                "one_sided_gap_lt_1e8": gap_ok,
                "best_standard": best_std,
                "mm_savings_vs_best_std_pct": float(savings_pct),
            })

    return {
        "panel": {"T": 12, "g": [4, 7, 10], "p_exact": ["3/20", "7/20", "1/4", "1/4"], "eps_exact": "1/20", "M_exact": "1/50"},
        "fixed_estimators_exact": fixed_exact,
        "standard_crossovers": {"csnt_to_csnyt_sigma": sig_nt_nyt, "csnyt_to_bjs_sigma": sig_nyt_bjs},
        "n_canonical_points": len(canonical_points),
        "n_dense_plotted_points": len(dense_gaps),
        "points": canonical_points,
        "dense_plotted_points": dense_gaps,
        "min_optimality_gap": min_gap,
        "max_optimality_gap": max_gap,
        "exact_rational_ok": exact_ok,
        "all_one_sided_gaps_lt_1e8": all_gaps_ok,
        "passed": bool(exact_ok and all_gaps_ok),
    }


def verify_pinned_vs_symmetric_sensitivity() -> dict[str, Any]:
    """
    Compare symmetric Delta(eps, M) vs reference-pinned Delta_pin(eps, M) (delta_{c,g_c-1}=0).
    Explicitly records:
    - Bias reversals of Witnesses 1B and 2B at their stated M (and exact 1/2 rescaling at M/2)
    - Pinned bias orderings on Showcases (a)-(c) and Frontier
    - Pinned RMSE Panel (b) BJS/CS-NT ratio (1.74x vs 2.11x unpinned) and pinned frontier crossovers
    """
    cases = [
        ("Witness 1A (M=0)", o.PanelSpec(80, (2, 5, 14), (Fraction(1, 10000), Fraction(73, 100), Fraction(27, 200), Fraction(1349, 10000))), 1.0, 0.0),
        ("Witness 1B (M=1/2000)", o.PanelSpec(80, (2, 5, 14), (Fraction(1, 10000), Fraction(73, 100), Fraction(27, 200), Fraction(1349, 10000))), 1.0, 1.0 / 2000.0),
        ("Witness 1A pinned rescaled M/2=1/4000", o.PanelSpec(80, (2, 5, 14), (Fraction(1, 10000), Fraction(73, 100), Fraction(27, 200), Fraction(1349, 10000))), 1.0, 1.0 / 4000.0),
        ("Witness 2A (M=0)", o.PanelSpec(200, (2, 8, 25), (Fraction(1, 100), Fraction(78, 100), Fraction(11, 100), Fraction(10, 100))), 1.0, 0.0),
        ("Witness 2B (M=1/1000)", o.PanelSpec(200, (2, 8, 25), (Fraction(1, 100), Fraction(78, 100), Fraction(11, 100), Fraction(10, 100))), 1.0, 1.0 / 1000.0),
        ("Witness 2A pinned rescaled M/2=1/2000", o.PanelSpec(200, (2, 8, 25), (Fraction(1, 100), Fraction(78, 100), Fraction(11, 100), Fraction(10, 100))), 1.0, 1.0 / 2000.0),
        ("Witness 3 (CS-NYT, M=10)", o.PanelSpec(4, (2, 3), (Fraction(1, 10), Fraction(9, 20), Fraction(9, 20))), 1.0, 10.0),
        ("Panel (a)", o.PanelSpec(14, (6, 9, 12), (Fraction(1, 20), Fraction(10, 20), Fraction(5, 20), Fraction(4, 20))), 0.02, 0.01),
        ("Panel (b)", o.PanelSpec(10, (8, 9), (Fraction(4, 10), Fraction(3, 10), Fraction(3, 10))), 0.25, 0.02),
        ("Panel (c)", o.PanelSpec(14, (2, 5, 8), (Fraction(1, 5), Fraction(2, 5), Fraction(1, 5), Fraction(1, 5))), 0.05, 0.03),
        ("Frontier panel", o.PanelSpec(12, (4, 7, 10), (Fraction(3, 20), Fraction(7, 20), Fraction(5, 20), Fraction(5, 20))), 0.05, 0.02),
    ]
    rows: list[dict[str, Any]] = []
    for label, pan, eps, M in cases:
        W_nt = o.weights_cs_nt_float(pan)
        W_nyt = o.weights_cs_nyt_float(pan)
        W_bjs = o.weights_bjs_float(pan)
        sym_nt = o.worst_case_bias_lp(pan, W_nt, eps, M)["bias"]
        sym_nyt = o.worst_case_bias_lp(pan, W_nyt, eps, M)["bias"]
        sym_bjs = o.worst_case_bias_lp(pan, W_bjs, eps, M)["bias"]
        pin_nt = o.worst_case_bias_pinned_lp(pan, W_nt, eps, M)["bias"]
        pin_nyt = o.worst_case_bias_pinned_lp(pan, W_nyt, eps, M)["bias"]
        pin_bjs = o.worst_case_bias_pinned_lp(pan, W_bjs, eps, M)["bias"]
        rows.append({
            "label": label,
            "symmetric": {"CS-NT": sym_nt, "CS-NYT": sym_nyt, "BJS": sym_bjs, "BJS_minus_CSNT": sym_bjs - sym_nt},
            "pinned_delta_g_minus_1_eq_0": {"CS-NT": pin_nt, "CS-NYT": pin_nyt, "BJS": pin_bjs, "BJS_minus_CSNT": pin_bjs - pin_nt},
        })

    # Verify exact M=0 halving, 1B/2B sign reversal at stated M, and witness-specific 1/2 rescaling at M/2
    require(abs(rows[0]["pinned_delta_g_minus_1_eq_0"]["BJS"] - 0.5 * rows[0]["symmetric"]["BJS"]) < 1e-10, "Pinned M=0 halving check failed (1A)")
    require(rows[1]["pinned_delta_g_minus_1_eq_0"]["BJS_minus_CSNT"] > 0.0, "Expected 1B pinned sign reversal at M=1/2000")
    require(rows[4]["pinned_delta_g_minus_1_eq_0"]["BJS_minus_CSNT"] > 0.0, "Expected 2B pinned sign reversal at M=1/1000")
    require(abs(rows[2]["pinned_delta_g_minus_1_eq_0"]["BJS_minus_CSNT"] - 0.5 * rows[1]["symmetric"]["BJS_minus_CSNT"]) < 1e-10, "Expected witness-specific 1/2 rescaling for 1B at M/2")
    require(abs(rows[5]["pinned_delta_g_minus_1_eq_0"]["BJS_minus_CSNT"] - 0.5 * rows[4]["symmetric"]["BJS_minus_CSNT"]) < 1e-10, "Expected witness-specific 1/2 rescaling for 2B at M/2")

    # Explicitly assert preserved fixed-estimator bias orderings under pinning (float64 LP checks)
    def _rank_order(d: dict[str, float]) -> list[str]:
        return sorted(("CS-NT", "CS-NYT", "BJS"), key=lambda k: d[k])

    for idx in (6, 7, 8, 9, 10):  # Witness 3, Panels (a)-(c), Frontier
        require(
            _rank_order(rows[idx]["symmetric"]) == _rank_order(rows[idx]["pinned_delta_g_minus_1_eq_0"]),
            f"Pinned bias ordering mismatch on {rows[idx]['label']}",
        )

    # Pinned RMSE impact on Panel (b) and Frontier crossovers
    pb = o.PanelSpec(10, (8, 9), (Fraction(4, 10), Fraction(3, 10), Fraction(3, 10)))
    r_nt_b_pin = float(np.sqrt(rows[8]["pinned_delta_g_minus_1_eq_0"]["CS-NT"] ** 2 + 0.04 ** 2 * o.variance_float(pb, o.weights_cs_nt_float(pb))))
    r_bjs_b_pin = float(np.sqrt(rows[8]["pinned_delta_g_minus_1_eq_0"]["BJS"] ** 2 + 0.04 ** 2 * o.variance_float(pb, o.weights_bjs_float(pb))))
    bjs_over_csnt_b_pin = r_bjs_b_pin / r_nt_b_pin
    require(1.73 < bjs_over_csnt_b_pin < 1.75, f"Unexpected pinned Panel (b) BJS/CS-NT RMSE ratio: {bjs_over_csnt_b_pin}")

    fp = o.PanelSpec(12, (4, 7, 10), (Fraction(3, 20), Fraction(7, 20), Fraction(5, 20), Fraction(5, 20)))
    v_nt_f = o.variance_float(fp, o.weights_cs_nt_float(fp))
    v_nyt_f = o.variance_float(fp, o.weights_cs_nyt_float(fp))
    v_bjs_f = o.variance_float(fp, o.weights_bjs_float(fp))
    bp_nt = rows[10]["pinned_delta_g_minus_1_eq_0"]["CS-NT"]
    bp_nyt = rows[10]["pinned_delta_g_minus_1_eq_0"]["CS-NYT"]
    bp_bjs = rows[10]["pinned_delta_g_minus_1_eq_0"]["BJS"]
    pin_sig_12 = float(np.sqrt((bp_nyt ** 2 - bp_nt ** 2) / (v_nt_f - v_nyt_f)))
    pin_sig_23 = float(np.sqrt((bp_bjs ** 2 - bp_nyt ** 2) / (v_nyt_f - v_bjs_f)))
    require(0.072 < pin_sig_12 < 0.074 and 0.126 < pin_sig_23 < 0.129, f"Unexpected pinned frontier crossovers: {pin_sig_12}, {pin_sig_23}")

    return {
        "certification_mode": "float64_highs_lp",
        "cases": rows,
        "pinned_rmse_impacts": {
            "panel_b_csnt_rmse": r_nt_b_pin,
            "panel_b_bjs_rmse": r_bjs_b_pin,
            "panel_b_bjs_over_csnt_rmse": bjs_over_csnt_b_pin,
            "frontier_csnt_to_csnyt_sigma": pin_sig_12,
            "frontier_csnyt_to_bjs_sigma": pin_sig_23,
        },
        "passed": True,
    }


def main() -> int:
    t0 = time.time()
    spec_path = SCRIPT_DIR / "SPEC.md"
    oracle_path = SCRIPT_DIR / "oracle.py"
    fig_path = SCRIPT_DIR / "fig_econ_004_showdown.png"

    immutable_hashes = {
        "SPEC.md": sha256_file(spec_path),
        "oracle.py": sha256_file(oracle_path),
    }

    # 1. Structural & Admissibility Battery (exact Fraction + <1e-11 float + BLUE check)
    structural_checks: list[dict[str, Any]] = []
    for T, g, p in [
        (3, (2,), (Fraction(1, 2), Fraction(1, 2))),
        (6, (2, 4), (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))),
        (8, (2, 4, 6), (Fraction(1, 10), Fraction(3, 10), Fraction(3, 10), Fraction(3, 10))),
    ]:
        panel = o.PanelSpec(T=T, g=g, p=p)
        W_bjs_f = o.weights_bjs_float(panel)
        mm0 = o.solve_minimax_mse(panel, 0.0, 0.0, 0.5)
        blue_diff = float(np.max(np.abs(W_bjs_f - mm0["W"])))
        require(blue_diff < 1e-11, f"BLUE check failed on T={T}, g={g}: diff={blue_diff}")

        W_mmb_ex = o.weights_minimax_bias_exact(panel)
        c_mmb_1 = o.exact_rational_bias_certificate(panel, W_mmb_ex, Fraction(1, 10), Fraction(1, 5))
        c_mmb_2 = o.exact_rational_bias_certificate(panel, W_mmb_ex, Fraction(10), Fraction(1, 5))
        eps_inv_ok = bool(c_mmb_1["passed"] and c_mmb_2["passed"] and c_mmb_1["primal_obj"] == c_mmb_2["primal_obj"])
        require(eps_inv_ok, f"Minimax-Bias eps-invariance failed on T={T}, g={g}")

        structural_checks.append({
            "T": T,
            "g": list(g),
            "blue_match_err": blue_diff,
            "mm_bias_eps_invariance_exact": str(c_mmb_1["primal_obj"]),
            "exact_rational_ok": eps_inv_ok,
            "passed": bool(blue_diff < 1e-11 and eps_inv_ok),
        })

    # 2. Theorem 1 Spot-Checks (C=1: Minimax-Bias < CS-NT < BJS in exact Fraction)
    c1_checks: list[dict[str, Any]] = []
    for T, g1, p0, M_f in [
        (3, 2, Fraction(1, 2), Fraction(1, 10)),
        (6, 4, Fraction(1, 5), Fraction(0)),
        (8, 5, Fraction(3, 10), Fraction(1, 2)),
    ]:
        panel = o.PanelSpec(T=T, g=(g1,), p=(p0, Fraction(1) - p0))
        c_mmb = o.exact_rational_bias_certificate(panel, o.weights_minimax_bias_exact(panel), Fraction(1), M_f)
        c_nt = o.exact_rational_bias_certificate(panel, o.weights_cs_nt_exact(panel), Fraction(1), M_f)
        c_bjs = o.exact_rational_bias_certificate(panel, o.weights_bjs_exact(panel), Fraction(1), M_f)
        mmb_lt_nt = bool(c_mmb["primal_obj"] < c_nt["primal_obj"])
        nt_lt_bjs = bool(c_nt["primal_obj"] < c_bjs["primal_obj"])
        require(mmb_lt_nt and nt_lt_bjs, f"C=1 ordering failed on T={T}, g1={g1}, M={M_f}")
        c1_checks.append({
            "T": T,
            "g": [g1],
            "M_exact": str(M_f),
            "mm_bias_exact": str(c_mmb["primal_obj"]),
            "cs_nt_exact": str(c_nt["primal_obj"]),
            "bjs_exact": str(c_bjs["primal_obj"]),
            "strict_mmb_lt_csnt": mmb_lt_nt,
            "strict_csnt_lt_bjs": nt_lt_bjs,
            "exact_rational_ok": bool(c_mmb["passed"] and c_nt["passed"] and c_bjs["passed"] and mmb_lt_nt and nt_lt_bjs),
            "passed": bool(c_mmb["passed"] and c_nt["passed"] and c_bjs["passed"] and mmb_lt_nt and nt_lt_bjs),
        })

    # 3. Theorem 2 Exact-Rational Counterexamples & Cohort Decompositions
    counterexamples = [
        verify_counterexample_exact(
            "Witness 1A: Compact C=3, T=80 BJS < CS-NT (M=0)",
            T=80,
            g=(2, 5, 14),
            p_frac=(Fraction(1, 10000), Fraction(7300, 10000), Fraction(1350, 10000), Fraction(1349, 10000)),
            eps_frac=Fraction(1),
            M_frac=Fraction(0),
            compare_est="BJS",
        ),
        verify_counterexample_exact(
            "Witness 1B: Compact C=3, T=80 BJS < CS-NT (M=1/2000)",
            T=80,
            g=(2, 5, 14),
            p_frac=(Fraction(1, 10000), Fraction(7300, 10000), Fraction(1350, 10000), Fraction(1349, 10000)),
            eps_frac=Fraction(1),
            M_frac=Fraction(1, 2000),
            compare_est="BJS",
        ),
        verify_counterexample_exact(
            "Witness 2A: Clean percentage C=3, T=200 BJS < CS-NT (M=0)",
            T=200,
            g=(2, 8, 25),
            p_frac=(Fraction(1, 100), Fraction(78, 100), Fraction(11, 100), Fraction(10, 100)),
            eps_frac=Fraction(1),
            M_frac=Fraction(0),
            compare_est="BJS",
        ),
        verify_counterexample_exact(
            "Witness 2B: Clean percentage C=3, T=200 BJS < CS-NT (M=1/1000)",
            T=200,
            g=(2, 8, 25),
            p_frac=(Fraction(1, 100), Fraction(78, 100), Fraction(11, 100), Fraction(10, 100)),
            eps_frac=Fraction(1),
            M_frac=Fraction(1, 1000),
            compare_est="BJS",
        ),
        verify_counterexample_exact(
            "Witness 3: Minimal C=2, T=4 CS-NYT < CS-NT (M=10)",
            T=4,
            g=(2, 3),
            p_frac=(Fraction(1, 10), Fraction(9, 20), Fraction(9, 20)),
            eps_frac=Fraction(1),
            M_frac=Fraction(10),
            compare_est="CS-NYT",
        ),
    ]
    cohort_decomp_check = verify_witness_cohort_decompositions(counterexamples)

    # 4. Search-Selected Showcase Panels (min cohort share >= 0.05)
    showcases = {
        "panel_a_csnt_loses_to_bjs": verify_showcase_panel(
            "Panel (a): CS-NT loses sharply to BJS (small never-treated share, noisy panel)",
            T=14,
            g=(6, 9, 12),
            p_frac=(Fraction(1, 20), Fraction(10, 20), Fraction(5, 20), Fraction(4, 20)),
            eps_frac=Fraction(1, 50),
            M_frac=Fraction(1, 100),
            sigma=0.35,
        ),
        "panel_b_bjs_loses_to_csnt": verify_showcase_panel(
            "Panel (b): BJS loses sharply to CS-NT (long pre-period, short post-horizon, low noise)",
            T=10,
            g=(8, 9),
            p_frac=(Fraction(4, 10), Fraction(3, 10), Fraction(3, 10)),
            eps_frac=Fraction(1, 4),
            M_frac=Fraction(1, 50),
            sigma=0.04,
        ),
        "panel_c_bounded_pretrend_sign_flip": verify_showcase_panel(
            "Panel (c): Bounded pre-trend (|delta_pre|<=0.05) with compounding post-drift (max |delta|=3.59) flips sign of BJS/CS-NT/CS-NYT",
            T=14,
            g=(2, 5, 8),
            p_frac=(Fraction(1, 5), Fraction(2, 5), Fraction(1, 5), Fraction(1, 5)),
            eps_frac=Fraction(1, 20),
            M_frac=Fraction(3, 100),
            sigma=0.05,
            expect_sign_flip=True,
        ),
    }

    ratio_a_ok = bool(showcases["panel_a_csnt_loses_to_bjs"]["ratios"]["csnt_over_bjs_rmse"] > 2.0)
    ratio_b_ok = bool(showcases["panel_b_bjs_loses_to_csnt"]["ratios"]["bjs_over_csnt_rmse"] > 2.0)
    require(ratio_a_ok and ratio_b_ok, "Showcase 2x RMSE ratio checks failed")

    # 5. Certified 3-Regime RMSE Frontier (all 52 plotted points certified to 0 <= gap < 1e-8)
    frontier_check = verify_rmse_frontier()

    # 6. Pinned delta_{g-1}=0 vs Symmetric |delta_pre|<=eps sensitivity check
    sensitivity_check = verify_pinned_vs_symmetric_sensitivity()

    # 7. Figure verification
    fig_ok = bool(fig_path.is_file() and fig_path.stat().st_size > 50_000)
    require(fig_ok, "Missing or invalid showdown PNG")
    fig_sha = sha256_file(fig_path)

    # Dynamically compute exact_rational_verified and overall_status from actual check booleans
    exact_rational_verified = bool(
        all(c["exact_rational_ok"] for c in structural_checks)
        and all(c["exact_rational_ok"] for c in c1_checks)
        and all(c["exact_rational_ok"] for c in counterexamples)
        and cohort_decomp_check["exact_rational_ok"]
        and all(sc["exact_rational_ok"] for sc in showcases.values())
        and frontier_check["exact_rational_ok"]
    )
    all_passed = bool(
        exact_rational_verified
        and all(c["passed"] for c in structural_checks)
        and all(c["passed"] for c in c1_checks)
        and all(c["passed"] for c in counterexamples)
        and cohort_decomp_check["passed"]
        and all(sc["passed"] for sc in showcases.values())
        and ratio_a_ok
        and ratio_b_ok
        and frontier_check["passed"]
        and sensitivity_check["passed"]
        and fig_ok
    )
    overall_status = "PASS" if all_passed else "FAIL"

    elapsed = time.time() - t0
    # Deterministic JSON output (no elapsed_seconds or timestamps -> byte-for-byte reproducible)
    report = {
        "campaign": "ECON-004",
        "slug": "econ_004_did_minimax",
        "overall_status": overall_status,
        "exact_rational_verified": exact_rational_verified,
        "conjecture_verdict": "DISPROVED_BY_EXACT_RATIONAL_C3_WITNESSES__PROVED_FOR_NONPOS_PREWEIGHTS_AND_C1",
        "immutable_hashes": immutable_hashes,
        "figure_sha256": fig_sha,
        "structural_checks": structural_checks,
        "theorem_1_c1_spot_checks": c1_checks,
        "theorem_2_exact_rational_counterexamples": counterexamples,
        "theorem_2_cohort_decompositions_exact": cohort_decomp_check,
        "showcase_panels": showcases,
        "rmse_frontier_certification": frontier_check,
        "pinned_vs_symmetric_sensitivity": sensitivity_check,
    }

    out_path = SCRIPT_DIR / "verification.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    require(all_passed, "Computed overall_status != PASS")

    print(f"[PASS] Campaign ECON-004 full exact-rational & numerical verification passed in {elapsed:.2f}s.")
    print(f"       Wrote deterministic {out_path}")
    for ce in counterexamples:
        print(
            f"       [EXACT CERT] {ce['label']}: "
            f"{ce['compare_estimator']}={ce['cmp_bias_float']:.6f} < CS-NT={ce['cs_nt_bias_float']:.6f} "
            f"(diff={ce['diff_exact_float']:+.6f}, rel={ce['rel_diff_pct']:+.4f}%)"
        )
    w1a_d = cohort_decomp_check["witness_decompositions_m0"]["witness_1a_T80"]
    print(
        f"       [COHORT DEC] Witness 1A exact M=0: C1={w1a_d['cohort_1_penalty_float']:+.6f}, "
        f"C2+C3={w1a_d['later_cohorts_gain_float']:+.6f}, net={w1a_d['net_diff_float']:+.6f}"
    )
    print(
        f"       [FRONTIER  ] All {frontier_check['n_dense_plotted_points']} plotted points "
        f"({frontier_check['n_canonical_points']} canonical) certified: "
        f"gap in [{frontier_check['min_optimality_gap']:.2e}, {frontier_check['max_optimality_gap']:.2e}] (<1e-8 one-sided)"
    )
    pin_imp = sensitivity_check["pinned_rmse_impacts"]
    print(
        f"       [PINNED    ] Panel (b) BJS/CS-NT RMSE={pin_imp['panel_b_bjs_over_csnt_rmse']:.2f}x | "
        f"Frontier crossovers: {pin_imp['frontier_csnt_to_csnyt_sigma']:.4f}, {pin_imp['frontier_csnyt_to_bjs_sigma']:.4f}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
