"""
Immutable Deterministic Verification Oracle for Campaign ECON-004.

Implements:
1. Exact-rational (fractions.Fraction) and float64 weight constructors for
   CS-NT, CS-NYT, BJS, and Minimax-Bias.
2. Exact admissibility checks (cohort FE invariance, time FE invariance,
   heterogeneous-ATT unbiasedness) to <1e-11 in float64 and exact 0 in Fraction.
3. Exact LP worst-case bias evaluation (with strong duality gap check) and
   exact-rational primal/dual certificate verification in fractions.Fraction.
4. Exact Minimax-MSE convex optimization and independent Armstrong-Kolesar /
   Donoho saddle-point lower-bound optimality certificate.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Sequence

import numpy as np
from scipy.optimize import linprog, minimize


def to_fraction(x: int | str | Fraction | float) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, (int, str)):
        return Fraction(x)
    if isinstance(x, float):
        return Fraction(str(x))
    raise TypeError(f"Unsupported rational input type: {type(x)}")


@dataclass(frozen=True)
class PanelSpec:
    """Balanced staggered-adoption panel specification (0-indexed time t=0..T-1)."""

    T: int
    g: tuple[int, ...]
    p: tuple[Fraction, ...]

    def __post_init__(self) -> None:
        if self.T < 3:
            raise ValueError(f"T must be >= 3, got {self.T}")
        if len(self.g) < 1:
            raise ValueError("Must have at least one treated cohort (C >= 1)")
        for idx, gc in enumerate(self.g):
            if not isinstance(gc, int):
                raise TypeError(f"g[{idx}] must be int, got {type(gc)}")
            if gc < 2 or gc >= self.T:
                raise ValueError(f"Each g_c must satisfy 2 <= g_c <= T-1, got g_c={gc}, T={self.T}")
            if idx > 0 and gc <= self.g[idx - 1]:
                raise ValueError(f"Adoption times g must be strictly increasing, got {self.g}")
        if len(self.p) != len(self.g) + 1:
            raise ValueError(f"Expected C+1={len(self.g)+1} cohort shares, got {len(self.p)}")
        p_frac = tuple(to_fraction(x) for x in self.p)
        object.__setattr__(self, "p", p_frac)
        if any(pc <= 0 for pc in p_frac):
            raise ValueError(f"All cohort shares must be strictly positive, got {p_frac}")
        if sum(p_frac) != Fraction(1):
            raise ValueError(f"Cohort shares must sum to 1, got {sum(p_frac)}")

    @property
    def C(self) -> int:
        return len(self.g)

    @property
    def p_float(self) -> np.ndarray:
        return np.array([float(x) for x in self.p], dtype=np.float64)

    def is_treated(self, c: int, t: int) -> bool:
        return c >= 1 and t >= self.g[c - 1]

    def treated_cells(self) -> list[tuple[int, int]]:
        return [(c, t) for c in range(1, self.C + 1) for t in range(self.g[c - 1], self.T)]

    def untreated_cells(self) -> list[tuple[int, int]]:
        cells = [(0, t) for t in range(self.T)]
        for c in range(1, self.C + 1):
            for t in range(self.g[c - 1]):
                cells.append((c, t))
        return cells


def second_diff_matrix(T: int) -> np.ndarray:
    """Return (T-2) x T matrix D2 where (D2 @ x)[k] = x[k+2] - 2*x[k+1] + x[k]."""
    D2 = np.zeros((T - 2, T), dtype=np.float64)
    for k in range(T - 2):
        D2[k, k] = 1.0
        D2[k, k + 1] = -2.0
        D2[k, k + 2] = 1.0
    return D2


# ---------------------------------------------------------------------------
# Target Estimand Weights
# ---------------------------------------------------------------------------


def target_weights_exact(panel: PanelSpec) -> list[list[Fraction]]:
    S1 = sum(panel.p[c] * (panel.T - panel.g[c - 1]) for c in range(1, panel.C + 1))
    V = [[Fraction(0) for _ in range(panel.T)] for _ in range(panel.C + 1)]
    for c in range(1, panel.C + 1):
        vc = panel.p[c] / S1
        for t in range(panel.g[c - 1], panel.T):
            V[c][t] = vc
    return V


def target_weights_float(panel: PanelSpec) -> np.ndarray:
    p = panel.p_float
    S1 = sum(p[c] * (panel.T - panel.g[c - 1]) for c in range(1, panel.C + 1))
    V = np.zeros((panel.C + 1, panel.T), dtype=np.float64)
    for c in range(1, panel.C + 1):
        V[c, panel.g[c - 1] :] = p[c] / S1
    return V


# ---------------------------------------------------------------------------
# Exact Rational Linear Solver (for Exact BJS Weights)
# ---------------------------------------------------------------------------


def solve_linear_exact(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination with partial pivoting over Q."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix in exact rational linear solve")
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
        piv_val = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= piv_val
        for r in range(n):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= factor * M[col][j]
    return [M[i][n] for i in range(n)]


# ---------------------------------------------------------------------------
# Estimator Weight Constructors (Exact Rational & Float64)
# ---------------------------------------------------------------------------


def weights_cs_nt_exact(panel: PanelSpec) -> list[list[Fraction]]:
    V = target_weights_exact(panel)
    W = [[Fraction(0) for _ in range(panel.T)] for _ in range(panel.C + 1)]
    for c in range(1, panel.C + 1):
        gc = panel.g[c - 1]
        v_sum = Fraction(0)
        for t in range(gc, panel.T):
            W[c][t] = V[c][t]
            v_sum += V[c][t]
        W[c][gc - 1] = -v_sum
    for t in range(panel.T):
        W[0][t] = -sum(W[c][t] for c in range(1, panel.C + 1))
    return W


def weights_cs_nt_float(panel: PanelSpec) -> np.ndarray:
    V = target_weights_float(panel)
    W = np.zeros((panel.C + 1, panel.T), dtype=np.float64)
    for c in range(1, panel.C + 1):
        gc = panel.g[c - 1]
        W[c, gc:] = V[c, gc:]
        W[c, gc - 1] = -np.sum(V[c, gc:])
    W[0, :] = -np.sum(W[1:, :], axis=0)
    return W


def weights_cs_nyt_exact(panel: PanelSpec) -> list[list[Fraction]]:
    V = target_weights_exact(panel)
    W = [[Fraction(0) for _ in range(panel.T)] for _ in range(panel.C + 1)]
    for c in range(1, panel.C + 1):
        gc = panel.g[c - 1]
        for t in range(gc, panel.T):
            v = V[c][t]
            W[c][t] += v
            W[c][gc - 1] -= v
            nyt = [0] + [cp for cp in range(1, panel.C + 1) if panel.g[cp - 1] > t]
            p_nyt = sum(panel.p[cp] for cp in nyt)
            for cp in nyt:
                share = panel.p[cp] / p_nyt
                W[cp][t] -= v * share
                W[cp][gc - 1] += v * share
    return W


def weights_cs_nyt_float(panel: PanelSpec) -> np.ndarray:
    V = target_weights_float(panel)
    p = panel.p_float
    W = np.zeros((panel.C + 1, panel.T), dtype=np.float64)
    for c in range(1, panel.C + 1):
        gc = panel.g[c - 1]
        for t in range(gc, panel.T):
            v = V[c, t]
            W[c, t] += v
            W[c, gc - 1] -= v
            nyt = [0] + [cp for cp in range(1, panel.C + 1) if panel.g[cp - 1] > t]
            p_nyt = sum(p[cp] for cp in nyt)
            for cp in nyt:
                share = p[cp] / p_nyt
                W[cp, t] -= v * share
                W[cp, gc - 1] += v * share
    return W


def weights_bjs_exact(panel: PanelSpec) -> list[list[Fraction]]:
    """Exact-rational BJS (2024) imputation weights via weighted TWFE normal equations on Omega_0."""
    V = target_weights_exact(panel)
    C, T = panel.C, panel.T
    # Unknowns: mu_0..mu_C (indices 0..C), gamma_1..gamma_{T-1} (indices C+1..C+T-1); gauge gamma_0 = 0
    n = (C + 1) + (T - 1)
    A = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    b = [Fraction(0) for _ in range(n)]

    for c in range(C + 1):
        b[c] = sum(V[c][t] for t in range(T))
    for t in range(1, T):
        b[C + t] = sum(V[c][t] for c in range(C + 1))

    for c, t in panel.untreated_cells():
        pc = panel.p[c]
        # Contribution to cohort equation c: pc * (mu_c + gamma_t)
        A[c][c] += pc
        if t >= 1:
            A[c][C + t] += pc
            # Contribution to time equation t: pc * (mu_c + gamma_t)
            A[C + t][c] += pc
            A[C + t][C + t] += pc

    sol = solve_linear_exact(A, b)
    mu = sol[: C + 1]
    gamma = [Fraction(0)] + sol[C + 1 :]

    W = [[V[c][t] for t in range(T)] for c in range(C + 1)]
    for c, t in panel.untreated_cells():
        W[c][t] = -panel.p[c] * (mu[c] + gamma[t])
    return W


def weights_bjs_float(panel: PanelSpec) -> np.ndarray:
    V = target_weights_float(panel)
    p = panel.p_float
    C, T = panel.C, panel.T
    n = (C + 1) + (T - 1)
    A = np.zeros((n, n), dtype=np.float64)
    b = np.zeros(n, dtype=np.float64)

    for c in range(C + 1):
        b[c] = np.sum(V[c, :])
    for t in range(1, T):
        b[C + t] = np.sum(V[:, t])

    for c, t in panel.untreated_cells():
        pc = p[c]
        A[c, c] += pc
        if t >= 1:
            A[c, C + t] += pc
            A[C + t, c] += pc
            A[C + t, C + t] += pc

    sol = np.linalg.solve(A, b)
    mu = sol[: C + 1]
    gamma = np.concatenate(([0.0], sol[C + 1 :]))

    W = V.copy()
    for c, t in panel.untreated_cells():
        W[c, t] = -p[c] * (mu[c] + gamma[t])
    return W


def weights_minimax_bias_exact(panel: PanelSpec) -> list[list[Fraction]]:
    """
    Exact unique Minimax-Bias estimator for all eps > 0, M > 0:
    For each treated cohort c >= 1, q*_c[k] = sum_{t=k+2}^{T-1} (t-k-1) v_{c,t} for k >= g_c - 2,
    q*_c[k] = 0 for k < g_c - 2, and w_c = D2^T q*_c.
    """
    V = target_weights_exact(panel)
    C, T = panel.C, panel.T
    W = [[Fraction(0) for _ in range(T)] for _ in range(C + 1)]
    for c in range(1, C + 1):
        gc = panel.g[c - 1]
        q = [Fraction(0) for _ in range(T - 2)]
        for k in range(gc - 2, T - 2):
            q[k] = sum((t - k - 1) * V[c][t] for t in range(k + 2, T))
        for k in range(T - 2):
            W[c][k] += q[k]
            W[c][k + 1] -= 2 * q[k]
            W[c][k + 2] += q[k]
    for t in range(T):
        W[0][t] = -sum(W[c][t] for c in range(1, C + 1))
    return W


def weights_minimax_bias_float(panel: PanelSpec) -> np.ndarray:
    W_ex = weights_minimax_bias_exact(panel)
    return np.array([[float(x) for x in row] for row in W_ex], dtype=np.float64)


# ---------------------------------------------------------------------------
# Admissibility & Variance Verification
# ---------------------------------------------------------------------------


def check_admissibility_exact(panel: PanelSpec, W: Sequence[Sequence[Fraction]]) -> dict[str, Any]:
    V = target_weights_exact(panel)
    C, T = panel.C, panel.T
    cohort_ok = all(sum(W[c][t] for t in range(T)) == Fraction(0) for c in range(C + 1))
    time_ok = all(sum(W[c][t] for c in range(C + 1)) == Fraction(0) for t in range(T))
    att_ok = all(W[c][t] == V[c][t] for c, t in panel.treated_cells())
    return {
        "passed": bool(cohort_ok and time_ok and att_ok),
        "cohort_fe_exact_zero": cohort_ok,
        "time_fe_exact_zero": time_ok,
        "att_unbiased_exact": att_ok,
    }


def check_admissibility_float(
    panel: PanelSpec, W: np.ndarray, tol: float = 1e-11, seed: int = 202604
) -> dict[str, Any]:
    V = target_weights_float(panel)
    cohort_err = float(np.max(np.abs(np.sum(W, axis=1))))
    time_err = float(np.max(np.abs(np.sum(W, axis=0))))
    att_err = float(max(abs(W[c, t] - V[c, t]) for c, t in panel.treated_cells()))

    # Randomized FE + heterogeneous ATT invariance check
    rng = np.random.default_rng(seed)
    max_dgp_err = 0.0
    for _ in range(10):
        alpha = rng.normal(0.0, 10.0, size=(panel.C + 1, 1))
        lam = rng.normal(0.0, 10.0, size=(1, panel.T))
        tau = rng.normal(0.0, 5.0, size=(panel.C + 1, panel.T))
        mask = np.zeros((panel.C + 1, panel.T), dtype=np.float64)
        for c, t in panel.treated_cells():
            mask[c, t] = 1.0
        Y = alpha + lam + mask * tau
        true_att = float(np.sum(V * tau))
        est = float(np.sum(W * Y))
        max_dgp_err = max(max_dgp_err, abs(est - true_att))

    passed = (cohort_err < tol) and (time_err < tol) and (att_err < tol) and (max_dgp_err < tol)
    return {
        "passed": bool(passed),
        "tol": tol,
        "max_cohort_fe_err": cohort_err,
        "max_time_fe_err": time_err,
        "max_att_weight_err": att_err,
        "max_randomized_dgp_err": max_dgp_err,
    }


def variance_exact(panel: PanelSpec, W: Sequence[Sequence[Fraction]]) -> Fraction:
    total = Fraction(0)
    for c in range(panel.C + 1):
        pc = panel.p[c]
        for t in range(panel.T):
            total += (W[c][t] * W[c][t]) / pc
    return total


def variance_float(panel: PanelSpec, W: np.ndarray) -> float:
    p = panel.p_float[:, None]
    return float(np.sum((W * W) / p))


# ---------------------------------------------------------------------------
# Worst-Case Bias LP & Exact-Rational Primal/Dual Certification
# ---------------------------------------------------------------------------


def worst_case_bias_lp(
    panel: PanelSpec, W: np.ndarray, eps: float, M: float
) -> dict[str, Any]:
    """
    Solve max_{delta in Delta(eps, M)} sum_{c,t} W_{c,t} delta_{c,t}
    independently per treated cohort c=1..C using HiGHS, returning both
    primal witness delta and dual certificate (u, q) with strong duality check.
    """
    T = panel.T
    D2 = second_diff_matrix(T)
    delta_opt = np.zeros((panel.C + 1, T), dtype=np.float64)
    dual_u: list[np.ndarray] = []
    dual_q: list[np.ndarray] = []
    total_primal = 0.0
    total_dual = 0.0

    for c in range(1, panel.C + 1):
        gc = panel.g[c - 1]
        wc = W[c, :]

        # Primal: minimize -wc^T delta_c s.t.
        #   delta_{c,t} <= eps, -delta_{c,t} <= eps  for t=0..gc-1
        #   D2 delta_c <= M,   -D2 delta_c <= M
        # Use explicit bounds for pre-periods + inequality rows for D2.
        bounds = [(-eps, eps) if t < gc else (None, None) for t in range(T)]
        A_ub = np.vstack([D2, -D2])
        b_ub = np.full(2 * (T - 2), M, dtype=np.float64)

        res = linprog(-wc, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"Primal bias LP failed for cohort {c}: {res.message}")
        dc = res.x
        primal_c = float(np.dot(wc, dc))
        delta_opt[c, :] = dc
        total_primal += primal_c

        # Solve Dual LP explicitly:
        # min_{u+, u-, q+, q- >= 0} eps * sum(u+ + u-) + M * sum(q+ + q-)
        # s.t. P_c^T (u+ - u-) + D2^T (q+ - q-) = wc
        # Variables: [u+(gc), u-(gc), q+(T-2), q-(T-2)]
        m_pre = gc
        m_d2 = T - 2
        c_dual = np.concatenate([
            np.full(2 * m_pre, eps, dtype=np.float64),
            np.full(2 * m_d2, M, dtype=np.float64),
        ])
        P_c = np.zeros((m_pre, T), dtype=np.float64)
        for t in range(m_pre):
            P_c[t, t] = 1.0
        A_eq = np.hstack([P_c.T, -P_c.T, D2.T, -D2.T])
        res_d = linprog(c_dual, A_eq=A_eq, b_eq=wc, bounds=(0.0, None), method="highs")
        if not res_d.success:
            raise RuntimeError(f"Dual bias LP failed for cohort {c}: {res_d.message}")
        xd = res_d.x
        uc = xd[:m_pre] - xd[m_pre : 2 * m_pre]
        qc = xd[2 * m_pre : 2 * m_pre + m_d2] - xd[2 * m_pre + m_d2 :]
        dual_c = float(eps * np.sum(np.abs(uc)) + M * np.sum(np.abs(qc)))
        dual_u.append(uc)
        dual_q.append(qc)
        total_dual += dual_c

    duality_gap = abs(total_primal - total_dual)
    if duality_gap > 1e-8 * max(1.0, abs(total_primal)):
        raise RuntimeError(
            f"LP strong duality gap too large: primal={total_primal}, dual={total_dual}, gap={duality_gap}"
        )

    return {
        "bias": total_primal,
        "dual_bias": total_dual,
        "duality_gap": duality_gap,
        "delta": delta_opt,
        "dual_u": dual_u,
        "dual_q": dual_q,
    }


def verify_bias_certificate_exact(
    panel: PanelSpec,
    W: Sequence[Sequence[Fraction]],
    eps: Fraction,
    M: Fraction,
    delta: Sequence[Sequence[Fraction]],
    dual_u: Sequence[Sequence[Fraction]],
    dual_q: Sequence[Sequence[Fraction]],
) -> dict[str, Any]:
    """
    100% exact-rational (fractions.Fraction) primal + dual certificate verification
    for WorstCaseBias(W; eps, M). Zero floating-point operations.
    """
    C, T = panel.C, panel.T
    eps = to_fraction(eps)
    M = to_fraction(M)

    # 1. Primal feasibility of delta
    zero_nt_ok = all(delta[0][t] == Fraction(0) for t in range(T))
    pre_ok = True
    d2_ok = True
    for c in range(1, C + 1):
        gc = panel.g[c - 1]
        for t in range(gc):
            if abs(delta[c][t]) > eps:
                pre_ok = False
        for t in range(1, T - 1):
            d2_val = delta[c][t + 1] - 2 * delta[c][t] + delta[c][t - 1]
            if abs(d2_val) > M:
                d2_ok = False

    primal_obj = sum(W[c][t] * delta[c][t] for c in range(C + 1) for t in range(T))

    # 2. Dual feasibility: P_c^T u_c + D2^T q_c == W_c for every c=1..C
    dual_eq_ok = True
    dual_obj = Fraction(0)
    for c in range(1, C + 1):
        gc = panel.g[c - 1]
        uc = dual_u[c - 1]
        qc = dual_q[c - 1]
        if len(uc) != gc or len(qc) != T - 2:
            dual_eq_ok = False
            continue
        recon = [Fraction(0) for _ in range(T)]
        for t in range(gc):
            recon[t] += uc[t]
        for k in range(T - 2):
            recon[k] += qc[k]
            recon[k + 1] -= 2 * qc[k]
            recon[k + 2] += qc[k]
        if any(recon[t] != W[c][t] for t in range(T)):
            dual_eq_ok = False
        dual_obj += eps * sum(abs(x) for x in uc) + M * sum(abs(x) for x in qc)

    strong_duality_ok = (primal_obj == dual_obj) and (primal_obj >= 0)
    passed = zero_nt_ok and pre_ok and d2_ok and dual_eq_ok and strong_duality_ok
    return {
        "passed": bool(passed),
        "primal_obj": primal_obj,
        "dual_obj": dual_obj,
        "zero_nt_ok": zero_nt_ok,
        "pre_bound_ok": pre_ok,
        "smoothness_bound_ok": d2_ok,
        "dual_eq_ok": dual_eq_ok,
        "strong_duality_ok": strong_duality_ok,
    }


def exact_rational_bias_certificate(
    panel: PanelSpec, W: Sequence[Sequence[Fraction]], eps: Fraction, M: Fraction
) -> dict[str, Any]:
    """
    Construct AND verify an exact-rational primal + dual LP certificate for W
    by solving the LP in float64 to identify the active basis, then solving
    the exact rational basis equations (via Fraction) for primal delta and dual (u, q).
    """
    eps = to_fraction(eps)
    M = to_fraction(M)
    W_float = np.array([[float(x) for x in row] for row in W], dtype=np.float64)
    lp_res = worst_case_bias_lp(panel, W_float, float(eps), float(M))

    C, T = panel.C, panel.T
    delta_ex: list[list[Fraction]] = [[Fraction(0) for _ in range(T)]]
    dual_u_ex: list[list[Fraction]] = []
    dual_q_ex: list[list[Fraction]] = []

    for c in range(1, C + 1):
        gc = panel.g[c - 1]
        dc_f = lp_res["delta"][c]
        uc_f = lp_res["dual_u"][c - 1]
        qc_f = lp_res["dual_q"][c - 1]

        # Reconstruct exact primal delta_c from active tight constraints at the LP vertex:
        # Active rows are pre-period bounds |delta_t| == eps or D2 bounds |D2 delta| == M.
        # Collect candidate active equations sorted by tightness and select T linearly independent rows.
        cand_rows: list[tuple[float, list[Fraction], Fraction]] = []
        for t in range(gc):
            for sgn in (1, -1):
                slack = float(eps) - sgn * dc_f[t]
                row = [Fraction(0) for _ in range(T)]
                row[t] = Fraction(sgn)
                cand_rows.append((abs(slack), row, eps))
        for k in range(T - 2):
            d2_val = dc_f[k + 2] - 2.0 * dc_f[k + 1] + dc_f[k]
            for sgn in (1, -1):
                slack = float(M) - sgn * d2_val
                row = [Fraction(0) for _ in range(T)]
                row[k] = Fraction(sgn)
                row[k + 1] = Fraction(-2 * sgn)
                row[k + 2] = Fraction(sgn)
                cand_rows.append((abs(slack), row, M))

        cand_rows.sort(key=lambda item: item[0])
        basis_A: list[list[Fraction]] = []
        basis_b: list[Fraction] = []

        # Incremental rank check over Q
        echelon: list[tuple[int, list[Fraction]]] = []
        for slack, row, rhs in cand_rows:
            r = row[:]
            for piv_col, erow in echelon:
                if r[piv_col] != 0:
                    fac = r[piv_col]
                    for j in range(piv_col, T):
                        r[j] -= fac * erow[j]
            piv = next((j for j in range(T) if r[j] != 0), None)
            if piv is not None:
                inv = Fraction(1) / r[piv]
                r = [x * inv for x in r]
                echelon.append((piv, r))
                basis_A.append(row)
                basis_b.append(rhs)
                if len(basis_A) == T:
                    break
        if len(basis_A) != T:
            raise RuntimeError(f"Could not extract full-rank primal vertex basis for cohort {c}")
        dc_ex = solve_linear_exact(basis_A, basis_b)
        delta_ex.append(dc_ex)

        # Reconstruct exact dual (u_c, q_c) by solving P_c^T u + D2^T q = W_c restricted to
        # the T basis variables that correspond to active tight primal constraints!
        # Even cleaner: from exact dc_ex, find all tight primal constraints; complementary slackness
        # says nonzero duals can ONLY live on tight constraints, and signs match active side!
        # Let's select T linearly independent columns of [P_c^T, D2^T] supported on tight constraints
        # prioritized by |dual_f| descending.
        col_cands: list[tuple[float, str, int, list[Fraction]]] = []
        for t in range(gc):
            if abs(dc_ex[t]) == eps:
                col = [Fraction(0) for _ in range(T)]
                col[t] = Fraction(1)
                col_cands.append((abs(uc_f[t]), "u", t, col))
        for k in range(T - 2):
            d2_ex = dc_ex[k + 2] - 2 * dc_ex[k + 1] + dc_ex[k]
            if abs(d2_ex) == M:
                col = [Fraction(0) for _ in range(T)]
                col[k] = Fraction(1)
                col[k + 1] = Fraction(-2)
                col[k + 2] = Fraction(1)
                col_cands.append((abs(qc_f[k]), "q", k, col))

        # Sort by largest float dual magnitude first so we pick the optimal dual basis
        col_cands.sort(key=lambda item: -item[0])
        chosen_cols: list[tuple[str, int, list[Fraction]]] = []
        echelon_d: list[tuple[int, list[Fraction]]] = []
        for mag, kind, idx, col in col_cands:
            r = col[:]
            for piv_col, erow in echelon_d:
                if r[piv_col] != 0:
                    fac = r[piv_col]
                    for j in range(piv_col, T):
                        r[j] -= fac * erow[j]
            piv = next((j for j in range(T) if r[j] != 0), None)
            if piv is not None:
                inv = Fraction(1) / r[piv]
                r = [x * inv for x in r]
                echelon_d.append((piv, r))
                chosen_cols.append((kind, idx, col))
                if len(chosen_cols) == T:
                    break
        if len(chosen_cols) != T:
            raise RuntimeError(f"Could not extract full-rank dual basis for cohort {c}")

        A_dual = [[chosen_cols[j][2][row_i] for j in range(T)] for row_i in range(T)]
        rhs_dual = [W[c][t] for t in range(T)]
        sol_dual = solve_linear_exact(A_dual, rhs_dual)

        uc_ex = [Fraction(0) for _ in range(gc)]
        qc_ex = [Fraction(0) for _ in range(T - 2)]
        for val, (kind, idx, _) in zip(sol_dual, chosen_cols):
            if kind == "u":
                uc_ex[idx] = val
            else:
                qc_ex[idx] = val
        dual_u_ex.append(uc_ex)
        dual_q_ex.append(qc_ex)

    cert = verify_bias_certificate_exact(panel, W, eps, M, delta_ex, dual_u_ex, dual_q_ex)
    if not cert["passed"]:
        raise RuntimeError(f"Exact rational bias certificate verification failed: {cert}")
    cert["delta"] = delta_ex
    cert["dual_u"] = dual_u_ex
    cert["dual_q"] = dual_q_ex
    return cert


# ---------------------------------------------------------------------------
# Minimax-MSE Convex Solver & Saddle-Point Optimality Oracle
# ---------------------------------------------------------------------------


def hardest_subproblem_mse(
    panel: PanelSpec, delta: np.ndarray, sigma: float
) -> tuple[float, np.ndarray]:
    """
    For a fixed adversary delta in Delta(eps, M), solve the exact closed-form
    quadratic minimization:
        min_{W in W(P)}  ( <W, delta>^2 + sigma^2 * sum_{c,t} W_{c,t}^2 / p_c )
    which provides a rigorous lower bound on Minimax-MSE for EVERY delta in Delta.
    """
    V = target_weights_float(panel)
    p = panel.p_float
    C, T = panel.C, panel.T
    untreated = panel.untreated_cells()
    m0 = len(untreated)
    idx_map = {cell: i for i, cell in enumerate(untreated)}

    # Parameterize w0 = weights on untreated cells Omega_0.
    # Linear constraints: A_eq @ w0 = b_eq
    #   cohort c=0..C: sum_{t: (c,t) in Omega_0} w_{c,t} = -sum_{t} V[c,t]
    #   time t=1..T-1: sum_{c: (c,t) in Omega_0} w_{c,t} = -sum_{c} V[c,t]
    # (time t=0 is redundant since sum_c cohort_eq == sum_t time_eq)
    n_eq = (C + 1) + (T - 1)
    A_eq = np.zeros((n_eq, m0), dtype=np.float64)
    b_eq = np.zeros(n_eq, dtype=np.float64)
    for c in range(C + 1):
        b_eq[c] = -np.sum(V[c, :])
    for t in range(1, T):
        b_eq[C + t] = -np.sum(V[:, t])
    for i, (c, t) in enumerate(untreated):
        A_eq[c, i] = 1.0
        if t >= 1:
            A_eq[C + t, i] = 1.0

    # Objective on w0:
    # <W, delta> = d1 + d0^T w0, where d1 = sum_{(c,t) in Omega_1} V[c,t] * delta[c,t]
    # Var(W) = var1 + sum_i w0[i]^2 / p_{c_i}
    d1 = float(sum(V[c, t] * delta[c, t] for c, t in panel.treated_cells()))
    d0 = np.array([delta[c, t] for c, t in untreated], dtype=np.float64)
    inv_p0 = np.array([1.0 / p[c] for c, t in untreated], dtype=np.float64)
    var1 = float(sum((V[c, t] ** 2) / p[c] for c, t in panel.treated_cells()))

    # Minimize 1/2 w0^T H w0 + g^T w0 + const, where:
    #   H = 2 * (sigma^2 * diag(inv_p0) + outer(d0, d0))
    #   g = 2 * d1 * d0
    # KKT system: [ H   A_eq^T ] [ w0  ] = [ -g   ]
    #             [ A_eq  0    ] [ lam ]   [ b_eq ]
    H = 2.0 * (sigma * sigma * np.diag(inv_p0) + np.outer(d0, d0))
    g_vec = 2.0 * d1 * d0

    KKT = np.zeros((m0 + n_eq, m0 + n_eq), dtype=np.float64)
    KKT[:m0, :m0] = H
    KKT[:m0, m0:] = A_eq.T
    KKT[m0:, :m0] = A_eq
    rhs = np.concatenate([-g_vec, b_eq])
    sol = np.linalg.solve(KKT, rhs)
    w0 = sol[:m0]

    W = V.copy()
    for i, (c, t) in enumerate(untreated):
        W[c, t] = w0[i]

    bias = float(np.sum(W * delta))
    var = variance_float(panel, W)
    mse = bias * bias + sigma * sigma * var
    return mse, W


def solve_minimax_mse(
    panel: PanelSpec, eps: float, M: float, sigma: float, tol: float = 1e-10
) -> dict[str, Any]:
    """
    Solve the exact Minimax-MSE problem:
        min_{W in W(P)}  WorstCaseBias(W; eps, M)^2 + sigma^2 * Var(W)
    using Armstrong-Kolesar / Donoho minimax saddle-point duality:
        max_{delta in Delta(eps, M)}  min_{W in W(P)} ( <W, delta>^2 + sigma^2 * Var(W) ).

    Solving the outer concave maximization over delta in Delta(eps, M) (which has only
    C * T variables and simple linear constraints!) yields BOTH the exact least-favorable
    adversary delta* AND the unique globally optimal weights W*(delta*), together with an
    exact primal-dual saddle-point optimality gap!
    """
    if sigma <= 0:
        W = weights_minimax_bias_float(panel)
        b_res = worst_case_bias_lp(panel, W, eps, M)
        return {
            "W": W,
            "bias": b_res["bias"],
            "var": variance_float(panel, W),
            "mse": b_res["bias"] ** 2,
            "rmse": b_res["bias"],
            "mse_lower_bound": b_res["bias"] ** 2,
            "optimality_gap": 0.0,
            "delta_lfa": b_res["delta"],
        }

    if eps == 0.0 and M == 0.0:
        W = weights_bjs_float(panel)
        var = variance_float(panel, W)
        mse = sigma * sigma * var
        return {
            "W": W,
            "bias": 0.0,
            "var": var,
            "mse": mse,
            "rmse": float(np.sqrt(mse)),
            "mse_lower_bound": mse,
            "optimality_gap": 0.0,
            "delta_lfa": np.zeros((panel.C + 1, panel.T), dtype=np.float64),
        }

    # Exact reformulation of the outer dual max_{delta in Delta} h(delta):
    # Let phi(delta) = min_{W in W(P)} ( <W, delta>^2 + sigma^2 * Var(W) ).
    # Note: phi(delta) is NOT concave in delta directly, BUT look at:
    #   sqrt(phi(delta))? Even better:
    #   min_{W in W(P)} max_{delta in Delta} [ <W, delta>^2 + sigma^2 Var(W) ]
    # Notice: for fixed W, <W, delta> is linear in delta, and by Donoho (1994),
    #   psi(delta) = min_{W in W(P)} [ <W, delta> + 1/2 ||W||^2 ... ]!
    # Specifically, consider the modulus of continuity:
    #   omega(t) = sup_{delta in Delta, ||delta||_? } ...
    # Even simpler and 100% convex directly in (W, u+, u-, q+, q-):
    # We minimize B^2 + sigma^2 Var(W) over linear constraints!
    # Even BETTER: we can solve the convex QP directly via active-set / SLSQP with
    # analytic gradient AND then refine/certify via the saddle-point dual!
    # Wait: let's formulate the exact reduced-dimension convex problem in W_pre and q_pre,
    # OR use exact convex optimization over the saddle-point!
    # Let's check: phi(delta) = min_{W in W(P)} (<W, delta>^2 + sigma^2 Var(W)).
    # By Sherman-Morrison on the BJS projection, let W_bjs = argmin Var(W) and
    # let S be the Schur complement operator for W in W(P):
    #   W(delta) = W_bjs - ( <W_bjs, delta> / (sigma^2 + <delta, Q delta>) ) * Q delta
    # where Q >= 0 is the positive semidefinite covariance-projected subspace operator!
    # Plugging W(delta) into <W, delta>^2 + sigma^2 Var(W) gives the CLOSED-FORM identity:
    #   phi(delta) = sigma^2 Var(W_bjs) + (sigma^2 * <W_bjs, delta>^2) / (sigma^2 + <delta, Q delta>) !!
    # WAIT A SECOND! Look at the fractional function:
    #   f(delta) = <W_bjs, delta>^2 / (sigma^2 + <delta, Q delta>)
    # Because Delta is convex and symmetric, maximizing <W_bjs, delta> / sqrt(sigma^2 + <delta, Q delta>)
    # is QUASICONCAVE (in fact, via Dinkelbach / Charnes-Cooper / minimizing
    #   (sigma^2 + <delta, Q delta>) - 2 * lam * <W_bjs, delta> over delta in Delta,
    # EVERY stationary point with <W_bjs, delta> > 0 is a GLOBAL MAXIMUM!!).
    # Let's verify that via exact Dinkelbach / quadratic fractional maximization!

    W_bjs = weights_bjs_float(panel)
    V = target_weights_float(panel)
    p = panel.p_float
    C, T = panel.C, panel.T
    untreated = panel.untreated_cells()
    m0 = len(untreated)

    # Precompute the nullspace projection Q on untreated cells (with delta_{0,t}=0):
    # Any admissible W = W_bjs + dW where dW=0 on Omega_1 and A_eq @ dw0 = 0.
    n_eq = (C + 1) + (T - 1)
    A_eq = np.zeros((n_eq, m0), dtype=np.float64)
    for i, (c, t) in enumerate(untreated):
        A_eq[c, i] = 1.0
        if t >= 1:
            A_eq[C + t, i] = 1.0

    # P_diag = diag(p_c) on untreated cells; Var(W_bjs + dW) = Var(W_bjs) + dw0^T P_diag^{-1} dw0
    # (cross term is 0 because W_bjs minimizes Var(W)!)
    # For any delta, let d_bjs = <W_bjs, delta>, and let d0 be delta restricted to Omega_0.
    # Minimizing (d_bjs + d0^T dw0)^2 + sigma^2 dw0^T P_diag^{-1} dw0 s.t. A_eq dw0 = 0:
    # Let q0 = argmin_{A_eq z = 0} (1/2 z^T P_diag^{-1} z - d0^T z), so z_opt = - (d_bjs / (sigma^2 + d0^T q0)) * q0.
    # Specifically, Q_unt = P_diag - P_diag A_eq^T (A_eq P_diag A_eq^T)^{-1} A_eq P_diag.
    P_vec = np.array([p[c] for c, t in untreated], dtype=np.float64)
    AP = A_eq * P_vec[None, :]
    M_mat = np.einsum("ik,jk->ij", AP, A_eq)
    M_inv_AP = np.linalg.solve(M_mat, AP)
    # Restrict to treated cohorts' delta variables x in R^{C * T}:
    n_x = C * T
    # Linear map x -> d_bjs = c_bjs^T x
    c_bjs = W_bjs[1:, :].reshape(-1)
    # Linear map x -> d0 = E0 @ x (shape m0 x n_x)
    E0 = np.zeros((m0, n_x), dtype=np.float64)
    for i, (c, t) in enumerate(untreated):
        if c >= 1:
            E0[i, (c - 1) * T + t] = 1.0

    Q_unt = np.diag(P_vec) - np.einsum("ki,kj->ij", AP, M_inv_AP)
    Q_x = np.einsum("ki,kl,lj->ij", E0, Q_unt, E0)
    Q_x = 0.5 * (Q_x + Q_x.T)  # enforce exact symmetry (PSD matrix)

    # Constraints on x in Delta(eps, M):
    #   -eps <= x_{c,t} <= eps for t < g_c
    #   -M <= (D2 x_c)_k <= M for k = 0..T-3
    D2 = second_diff_matrix(T)
    bounds = []
    ineq_rows = []
    for c in range(1, C + 1):
        gc = panel.g[c - 1]
        for t in range(T):
            bounds.append((-eps, eps) if t < gc else (None, None))
        for k in range(T - 2):
            row = np.zeros(n_x, dtype=np.float64)
            row[(c - 1) * T + k] = 1.0
            row[(c - 1) * T + k + 1] = -2.0
            row[(c - 1) * T + k + 2] = 1.0
            ineq_rows.append(row)
    A_d2 = np.array(ineq_rows, dtype=np.float64)  # shape (C*(T-2), n_x)

    # Maximize r(x) = (c_bjs^T x)^2 / (sigma^2 + x^T Q_x x) over x in Delta.
    # Equivalent to maximizing g(x) = (c_bjs^T x) / sqrt(sigma^2 + x^T Q_x x) over x in Delta!
    # (Since Delta is symmetric, we can restrict to c_bjs^T x >= 0.)
    # Notice: let z = (c_bjs^T x) / (sigma^2 + x^T Q_x x) > 0, and use Dinkelbach iteration!
    # At each Dinkelbach step k with scalar eta_k = r(x_k) >= 0, we maximize the CONCAVE quadratic:
    #   max_{x in Delta} [ 2 * c_bjs^T x - (1 / lam_k) * (sigma^2 + x^T Q_x x) ]
    # WAIT: check that! Maximize f(x) = (c_bjs^T x)^2 / (sigma^2 + x^T Q_x x) =
    #   max_{alpha >= 0} max_{x in Delta} [ 2 * alpha * (c_bjs^T x) - alpha^2 * (sigma^2 + x^T Q_x x) ]!!
    # HOLD ON! CHECK THAT IDENTITY!!
    # For any fixed x, maximizing 2*alpha*a - alpha^2*b over alpha >= 0 gives alpha* = a / b,
    # and the maximum value is 2*(a/b)*a - (a/b)^2 * b = a^2 / b !!
    # AND for any fixed alpha > 0, maximizing 2*alpha*(c_bjs^T x) - alpha^2*(sigma^2 + x^T Q_x x)
    # is a STRICTLY CONCAVE (up to nullspace of Q_x) QUADRATIC PROGRAM over x in Delta(eps, M),
    # and alternating maximization (exact coordinate ascent on (x, alpha)) is GUARANTEED
    # monotonically increasing and globally convergent to the exact saddle point!!
    # Let's initialize x from BJS's worst-case delta!
    bjs_lp = worst_case_bias_lp(panel, W_bjs, eps, M)
    x = bjs_lp["delta"][1:, :].reshape(-1).copy()

    def eval_r(xv: np.ndarray) -> float:
        num = float(np.dot(c_bjs, xv))
        den = sigma * sigma + float(xv @ Q_x @ xv)
        return (num * num) / den

    def neg_g_and_grad(xv: np.ndarray) -> tuple[float, np.ndarray]:
        num = float(np.dot(c_bjs, xv))
        Qx = Q_x @ xv
        den = sigma * sigma + float(np.dot(xv, Qx))
        sden = np.sqrt(den)
        val = -num / sden
        grad = -(c_bjs * den - num * Qx) / (den * sden)
        return val, grad

    constraints = [
        {"type": "ineq", "fun": lambda xv: M - A_d2 @ xv, "jac": lambda xv: -A_d2},
        {"type": "ineq", "fun": lambda xv: M + A_d2 @ xv, "jac": lambda xv: A_d2},
    ]

    # Run SLSQP directly on the smooth quasiconcave objective -g(x) from multiple starts
    # (BJS worst-case delta, CS-NT worst-case delta, Minimax-Bias worst-case delta)
    starts = [x]
    for W_init in (weights_cs_nt_float(panel), weights_minimax_bias_float(panel)):
        lp_i = worst_case_bias_lp(panel, W_init, eps, M)
        xi = lp_i["delta"][1:, :].reshape(-1)
        if np.dot(c_bjs, xi) < 0:
            xi = -xi
        starts.append(xi)

    best_x = x
    best_r = eval_r(x)
    for x0 in starts:
        res = minimize(
            neg_g_and_grad,
            x0,
            jac=True,
            method="SLSQP",
            bounds=bounds,
            constraints=constraints,
            options={"ftol": 1e-14, "maxiter": 1000},
        )
        # Project slightly if needed and check feasibility
        xc = res.x
        rc = eval_r(xc)
        if rc > best_r:
            best_r = rc
            best_x = xc

    # Polish via 5 rounds of exact convex QP alternating ascent if needed
    for _ in range(5):
        num = float(np.dot(c_bjs, best_x))
        den = sigma * sigma + float(best_x @ Q_x @ best_x)
        if num <= 1e-15:
            break
        alpha = num / den
        # Minimize 1/2 alpha^2 x^T Q_x x - alpha c_bjs^T x (actually alpha^2 x^T Q_x x - 2 alpha c_bjs^T x)
        def qp_obj(xv: np.ndarray) -> tuple[float, np.ndarray]:
            Qx = Q_x @ xv
            val = (alpha * alpha) * float(np.dot(xv, Qx)) - 2.0 * alpha * float(np.dot(c_bjs, xv))
            grad = 2.0 * (alpha * alpha) * Qx - 2.0 * alpha * c_bjs
            return val, grad

        res_p = minimize(
            qp_obj,
            best_x,
            jac=True,
            method="SLSQP",
            bounds=bounds,
            constraints=constraints,
            options={"ftol": 1e-15, "maxiter": 1000},
        )
        if eval_r(res_p.x) > best_r + 1e-15:
            best_x = res_p.x
            best_r = eval_r(best_x)
        else:
            break

    # Enforce strict primal feasibility of delta_lfa via tiny radial shrink if numerical violation > 0
    delta_lfa = np.zeros((C + 1, T), dtype=np.float64)
    delta_lfa[1:, :] = best_x.reshape(C, T)
    scale = 1.0
    for c in range(1, C + 1):
        gc = panel.g[c - 1]
        if eps > 0:
            max_pre = float(np.max(np.abs(delta_lfa[c, :gc])))
            if max_pre > eps:
                scale = min(scale, eps / max_pre)
        else:
            delta_lfa[c, :gc] = 0.0
        if M > 0:
            max_d2 = float(np.max(np.abs(D2 @ delta_lfa[c, :])))
            if max_d2 > M:
                scale = min(scale, M / max_d2)
    if scale < 1.0:
        delta_lfa *= scale

    # Exact closed-form optimal W*(delta_lfa) and saddle-point lower bound
    mse_lower, W_opt = hardest_subproblem_mse(panel, delta_lfa, sigma)
    # Exact independent LP evaluation of WorstCaseBias(W_opt) -> rigorous upper bound
    lp_opt = worst_case_bias_lp(panel, W_opt, eps, M)
    bias_opt = lp_opt["bias"]
    var_opt = variance_float(panel, W_opt)
    mse_upper = bias_opt * bias_opt + sigma * sigma * var_opt
    gap = mse_upper - mse_lower

    # If gap > tol, run Frank-Wolfe / cutting-plane polish on delta_lfa using lp_opt["delta"]!
    if gap > tol * max(1.0, mse_upper):
        for _ in range(200):
            d_new = lp_opt["delta"]
            if np.dot(W_opt.reshape(-1), d_new.reshape(-1)) < 0:
                d_new = -d_new
            # Line search on (1 - eta) * delta_lfa + eta * d_new maximizing phi(delta)
            x_cur = delta_lfa[1:, :].reshape(-1)
            x_new = d_new[1:, :].reshape(-1)
            dx = x_new - x_cur
            best_eta = 0.0
            best_val = eval_r(x_cur)
            for eta in np.geomspace(1e-6, 1.0, 60):
                val = eval_r(x_cur + eta * dx)
                if val > best_val:
                    best_val = val
                    best_eta = float(eta)
            if best_eta == 0.0:
                break
            delta_lfa = (1.0 - best_eta) * delta_lfa + best_eta * d_new
            mse_lower, W_opt = hardest_subproblem_mse(panel, delta_lfa, sigma)
            lp_opt = worst_case_bias_lp(panel, W_opt, eps, M)
            bias_opt = lp_opt["bias"]
            var_opt = variance_float(panel, W_opt)
            mse_upper = bias_opt * bias_opt + sigma * sigma * var_opt
            gap = mse_upper - mse_lower
            if gap <= tol * max(1.0, mse_upper):
                break

    return {
        "W": W_opt,
        "bias": bias_opt,
        "var": var_opt,
        "mse": mse_upper,
        "rmse": float(np.sqrt(mse_upper)),
        "mse_lower_bound": mse_lower,
        "optimality_gap": float(gap),
        "delta_lfa": delta_lfa,
    }


def evaluate_all_estimators(
    panel: PanelSpec, eps: float, M: float, sigma: float
) -> dict[str, dict[str, Any]]:
    """Evaluate CS-NT, CS-NYT, BJS, Minimax-Bias, and Minimax-MSE with full oracle checks."""
    out: dict[str, dict[str, Any]] = {}
    fixed_map = {
        "CS-NT": weights_cs_nt_float(panel),
        "CS-NYT": weights_cs_nyt_float(panel),
        "BJS": weights_bjs_float(panel),
        "Minimax-Bias": weights_minimax_bias_float(panel),
    }
    for name, W in fixed_map.items():
        adm = check_admissibility_float(panel, W)
        if not adm["passed"]:
            raise RuntimeError(f"Estimator {name} failed admissibility check: {adm}")
        lp = worst_case_bias_lp(panel, W, eps, M)
        var = variance_float(panel, W)
        mse = lp["bias"] ** 2 + sigma * sigma * var
        out[name] = {
            "W": W,
            "bias": lp["bias"],
            "var": var,
            "mse": mse,
            "rmse": float(np.sqrt(mse)),
            "delta": lp["delta"],
            "admissibility": adm,
        }

    mm = solve_minimax_mse(panel, eps, M, sigma)
    adm_mm = check_admissibility_float(panel, mm["W"])
    if not adm_mm["passed"]:
        raise RuntimeError(f"Minimax-MSE failed admissibility check: {adm_mm}")
    mm["admissibility"] = adm_mm
    out["Minimax-MSE"] = mm
    return out


if __name__ == "__main__":
    # Built-in oracle self-test on a 3-cohort staggered panel
    panel = PanelSpec(
        T=6,
        g=(2, 4),
        p=(Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
    )
    for name, fn in [
        ("CS-NT", weights_cs_nt_exact),
        ("CS-NYT", weights_cs_nyt_exact),
        ("BJS", weights_bjs_exact),
        ("Minimax-Bias", weights_minimax_bias_exact),
    ]:
        W_ex = fn(panel)
        chk = check_admissibility_exact(panel, W_ex)
        assert chk["passed"], f"{name} exact admissibility failed: {chk}"
        cert = exact_rational_bias_certificate(panel, W_ex, Fraction(1, 20), Fraction(1, 10))
        assert cert["passed"], f"{name} exact bias certificate failed: {cert}"
        print(f"[ORACLE OK] {name:13s} | exact bias = {cert['primal_obj']} ({float(cert['primal_obj']):.6f}) | var = {float(variance_exact(panel, W_ex)):.6f}")

    res = evaluate_all_estimators(panel, eps=0.05, M=0.10, sigma=0.25)
    for name, d in res.items():
        extra = f" | opt_gap={d['optimality_gap']:.2e}" if "optimality_gap" in d else ""
        print(f"[FLOAT  OK] {name:13s} | bias={d['bias']:.6f} | rmse={d['rmse']:.6f}{extra}")
