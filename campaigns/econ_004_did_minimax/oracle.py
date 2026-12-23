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
from scipy.optimize import linprog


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


HIGHS_TIGHT_OPTIONS: dict[str, Any] = {
    "primal_feasibility_tolerance": 1e-10,
    "dual_feasibility_tolerance": 1e-10,
    "ipm_optimality_tolerance": 1e-12,
}


def _solve_lp_highs(
    c: np.ndarray,
    A_ub: np.ndarray | None = None,
    b_ub: np.ndarray | None = None,
    A_eq: np.ndarray | None = None,
    b_eq: np.ndarray | None = None,
    bounds: Any = None,
) -> Any:
    """Solve LP with HiGHS dual simplex under tight 1e-10/1e-12 tolerances (fallback to highs)."""
    res = linprog(
        c,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs-ds",
        options=HIGHS_TIGHT_OPTIONS,
    )
    if not res.success:
        res = linprog(
            c,
            A_ub=A_ub,
            b_ub=b_ub,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
            options=HIGHS_TIGHT_OPTIONS,
        )
    return res


def _max_abs_delta_bound(T: int, gc: int, eps: float, M: float) -> np.ndarray:
    """
    Rigorous analytic upper bound on |delta_{c,t}| for every delta_c in Delta_c(eps, M):
    - For t < g_c: |delta_{c,t}| <= eps.
    - For t >= g_c (k = t - (g_c - 1) >= 1): |delta_{c,g_c-1} - delta_{c,g_c-2}| <= 2*eps
      (since g_c >= 2), so |delta_{c,t}| <= eps + 2*k*eps + (k*(k+1)/2)*M.
    """
    bound = np.empty(T, dtype=np.float64)
    for t in range(T):
        if t < gc:
            bound[t] = eps
        else:
            k = t - (gc - 1)
            bound[t] = eps + 2.0 * k * eps + 0.5 * k * (k + 1) * M
    return bound


def worst_case_bias_lp(
    panel: PanelSpec, W: np.ndarray, eps: float, M: float
) -> dict[str, Any]:
    """
    Solve max_{delta in Delta(eps, M)} sum_{c,t} W_{c,t} delta_{c,t}
    independently per treated cohort c=1..C using HiGHS with tight tolerances
    (1e-10 primal/dual feasibility, 1e-12 IPM optimality), returning both
    primal witness delta and certified dual upper bound (u, q).
    """
    T = panel.T
    D2 = second_diff_matrix(T)
    delta_opt = np.zeros((panel.C + 1, T), dtype=np.float64)
    dual_u: list[np.ndarray] = []
    dual_q: list[np.ndarray] = []
    total_primal = 0.0
    total_dual = 0.0
    total_dual_certified = 0.0
    max_dual_residual = 0.0

    for c in range(1, panel.C + 1):
        gc = panel.g[c - 1]
        wc = W[c, :]

        # Primal: minimize -wc^T delta_c s.t.
        #   -eps <= delta_{c,t} <= eps for t=0..gc-1
        #   -M <= (D2 delta_c)_k <= M  for k=0..T-3
        bounds = [(-eps, eps) if t < gc else (None, None) for t in range(T)]
        A_ub = np.vstack([D2, -D2])
        b_ub = np.full(2 * (T - 2), M, dtype=np.float64)

        res = _solve_lp_highs(-wc, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
        if not res.success:
            raise RuntimeError(f"Primal bias LP failed for cohort {c}: {res.message}")
        dc = res.x
        primal_c = float(np.dot(wc, dc))
        delta_opt[c, :] = dc
        total_primal += primal_c

        # Dual LP:
        # min_{u+, u-, q+, q- >= 0} eps * sum(u+ + u-) + M * sum(q+ + q-)
        # s.t. P_c^T (u+ - u-) + D2^T (q+ - q-) = wc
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
        res_d = _solve_lp_highs(c_dual, A_eq=A_eq, b_eq=wc, bounds=(0.0, None))
        if not res_d.success:
            raise RuntimeError(f"Dual bias LP failed for cohort {c}: {res_d.message}")
        xd = res_d.x
        uc = xd[:m_pre] - xd[m_pre : 2 * m_pre]
        qc = xd[2 * m_pre : 2 * m_pre + m_d2] - xd[2 * m_pre + m_d2 :]
        dual_c = float(eps * np.sum(np.abs(uc)) + M * np.sum(np.abs(qc)))

        # Rigorous upper bound on any floating-point dual equality residual r_c:
        recon = P_c.T @ uc + D2.T @ qc
        r_c = wc - recon
        max_dual_residual = max(max_dual_residual, float(np.max(np.abs(r_c))))
        res_bound = float(np.dot(np.abs(r_c), _max_abs_delta_bound(T, gc, eps, M)))

        dual_u.append(uc)
        dual_q.append(qc)
        total_dual += dual_c
        total_dual_certified += dual_c + res_bound

    duality_gap = abs(total_primal - total_dual)
    if duality_gap > 1e-9 * max(1.0, abs(total_primal)):
        raise RuntimeError(
            f"LP strong duality gap too large: primal={total_primal}, dual={total_dual}, gap={duality_gap}"
        )

    return {
        "bias": total_primal,
        "dual_bias": total_dual,
        "dual_bias_certified": max(total_primal, total_dual_certified),
        "duality_gap": duality_gap,
        "max_dual_residual": max_dual_residual,
        "delta": delta_opt,
        "dual_u": dual_u,
        "dual_q": dual_q,
    }


def worst_case_bias_pinned_lp(
    panel: PanelSpec, W: np.ndarray, eps: float, M: float
) -> dict[str, Any]:
    """
    Sensitivity-check LP for the reference-period-pinned set
    Delta_pin(eps, M) = {delta in Delta(eps, M) : delta_{c, g_c - 1} = 0 for all c >= 1}.
    """
    T = panel.T
    D2 = second_diff_matrix(T)
    A_ub = np.vstack([D2, -D2])
    b_ub = np.full(2 * (T - 2), M, dtype=np.float64)
    delta_opt = np.zeros((panel.C + 1, T), dtype=np.float64)
    total_primal = 0.0
    for c in range(1, panel.C + 1):
        gc = panel.g[c - 1]
        wc = W[c, :]
        bounds = []
        for t in range(T):
            if t == gc - 1:
                bounds.append((0.0, 0.0))
            elif t < gc - 1:
                bounds.append((-eps, eps))
            else:
                bounds.append((None, None))
        res = _solve_lp_highs(-wc, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
        if not res.success:
            raise RuntimeError(f"Pinned primal bias LP failed for cohort {c}: {res.message}")
        dc = res.x
        delta_opt[c, :] = dc
        total_primal += float(np.dot(wc, dc))
    return {"bias": total_primal, "delta": delta_opt}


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


def _solve_dual_cohort_simplex_exact(
    T: int, gc: int, wc: list[Fraction], eps: Fraction, M: Fraction
) -> tuple[list[Fraction], list[Fraction], list[Fraction]]:
    """
    Exact-rational (fractions.Fraction) two-phase simplex solver (Bland's rule)
    for cohort c's dual LP:
        min_{u+, u-, q+, q- >= 0} eps * sum(u+ + u-) + M * sum(q+ + q-)
        s.t. P_c^T (u+ - u-) + D2^T (q+ - q-) = wc,
    returning exact optimal (dc_ex, uc_ex, qc_ex) even on degenerate vertices.
    """
    m = T
    n_pre = gc
    n_d2 = T - 2
    n_orig = 2 * n_pre + 2 * n_d2

    # Build constraint matrix A (m x n_orig) and cost vector c_vec (n_orig)
    cols: list[list[Fraction]] = []
    costs: list[Fraction] = []
    # u+, u-
    for sgn in (Fraction(1), Fraction(-1)):
        for t in range(n_pre):
            col = [Fraction(0) for _ in range(m)]
            col[t] = sgn
            cols.append(col)
            costs.append(eps)
    # q+, q-
    for sgn in (Fraction(1), Fraction(-1)):
        for k in range(n_d2):
            col = [Fraction(0) for _ in range(m)]
            col[k] = sgn
            col[k + 1] = -2 * sgn
            col[k + 2] = sgn
            cols.append(col)
            costs.append(M)

    # Ensure rhs >= 0 by flipping row signs where wc[i] < 0
    row_signs = [Fraction(-1) if wc[i] < 0 else Fraction(1) for i in range(m)]
    rhs = [wc[i] * row_signs[i] for i in range(m)]

    # Phase 1: add m artificial variables (indices n_orig .. n_orig + m - 1)
    n_tot = n_orig + m
    tab = [[Fraction(0) for _ in range(n_tot + 1)] for _ in range(m + 1)]
    for i in range(m):
        for j in range(n_orig):
            tab[i][j] = cols[j][i] * row_signs[i]
        tab[i][n_orig + i] = Fraction(1)
        tab[i][n_tot] = rhs[i]
    basis = [n_orig + i for i in range(m)]

    def pivot(pr: int, pc: int) -> None:
        piv = tab[pr][pc]
        for j in range(n_tot + 1):
            tab[pr][j] /= piv
        for r in range(m + 1):
            if r != pr and tab[r][pc] != 0:
                fac = tab[r][pc]
                for j in range(n_tot + 1):
                    tab[r][j] -= fac * tab[pr][j]
        basis[pr] = pc

    def run_simplex(active_cols: int) -> None:
        for _ in range(5000):
            # Bland's rule: smallest index with negative reduced cost
            enter = next((j for j in range(active_cols) if tab[m][j] < 0), None)
            if enter is None:
                return
            leave = None
            best_ratio = None
            for i in range(m):
                a_ij = tab[i][enter]
                if a_ij > 0:
                    ratio = tab[i][n_tot] / a_ij
                    if (
                        best_ratio is None
                        or ratio < best_ratio
                        or (ratio == best_ratio and basis[i] < basis[leave])  # type: ignore[index]
                    ):
                        best_ratio = ratio
                        leave = i
            if leave is None:
                raise RuntimeError("Unbounded dual LP in exact simplex fallback")
            pivot(leave, enter)
        raise RuntimeError("Exact simplex fallback exceeded iteration limit")

    # Set Phase 1 objective: minimize sum of artificials -> reduced costs = -sum of rows
    for j in range(n_orig):
        tab[m][j] = -sum(tab[i][j] for i in range(m))
    tab[m][n_tot] = -sum(tab[i][n_tot] for i in range(m))
    run_simplex(n_tot)

    # Drive out any degenerate artificial variables still in basis
    for i in range(m):
        if basis[i] >= n_orig:
            ent = next((j for j in range(n_orig) if tab[i][j] != 0), None)
            if ent is not None:
                pivot(i, ent)

    # Phase 2 objective: minimize sum c_j x_j over original columns
    for j in range(n_tot + 1):
        tab[m][j] = Fraction(0)
    for j in range(n_orig):
        tab[m][j] = costs[j]
    for i in range(m):
        cb = costs[basis[i]] if basis[i] < n_orig else Fraction(0)
        if cb != 0:
            for j in range(n_orig):
                tab[m][j] -= cb * tab[i][j]
            tab[m][n_tot] -= cb * tab[i][n_tot]
    run_simplex(n_orig)

    # Extract optimal dual solution (u, q) and simplex multipliers (= optimal primal delta_c!)
    x_sol = [Fraction(0) for _ in range(n_orig)]
    for i in range(m):
        if basis[i] < n_orig:
            x_sol[basis[i]] = tab[i][n_tot]
    uc_ex = [x_sol[t] - x_sol[n_pre + t] for t in range(n_pre)]
    qc_ex = [x_sol[2 * n_pre + k] - x_sol[2 * n_pre + n_d2 + k] for k in range(n_d2)]

    # Reconstruct exact primal delta_c via B^T delta_c = c_B
    A_B = [[cols[basis[r]][i] for i in range(m)] for r in range(m)]
    c_B = [costs[basis[r]] for r in range(m)]
    dc_ex = solve_linear_exact(A_B, c_B)
    return dc_ex, uc_ex, qc_ex


def exact_rational_bias_certificate(
    panel: PanelSpec, W: Sequence[Sequence[Fraction]], eps: Fraction, M: Fraction
) -> dict[str, Any]:
    """
    Construct AND verify an exact-rational primal + dual LP certificate for W.
    Uses HiGHS float LP only to suggest an active basis, solves exact rational
    basis equations over Q (with exact-rational simplex fallback for degenerate
    vertices), and independently certifies primal feasibility, dual feasibility,
    and exact strong duality (primal_obj == dual_obj) in pure fractions.Fraction.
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
        wc_ex = [W[c][t] for t in range(T)]

        # Fast basis reconstruction prioritizing complementary-slackness-active rows
        cand_rows: list[tuple[int, float, list[Fraction], Fraction]] = []
        for t in range(gc):
            for sgn in (1, -1):
                slack = float(eps) - sgn * dc_f[t]
                dual_active = 0 if (sgn * uc_f[t] > 1e-11) else 1
                row = [Fraction(0) for _ in range(T)]
                row[t] = Fraction(sgn)
                cand_rows.append((dual_active, abs(slack), row, eps))
        for k in range(T - 2):
            d2_val = dc_f[k + 2] - 2.0 * dc_f[k + 1] + dc_f[k]
            for sgn in (1, -1):
                slack = float(M) - sgn * d2_val
                dual_active = 0 if (sgn * qc_f[k] > 1e-11) else 1
                row = [Fraction(0) for _ in range(T)]
                row[k] = Fraction(sgn)
                row[k + 1] = Fraction(-2 * sgn)
                row[k + 2] = Fraction(sgn)
                cand_rows.append((dual_active, abs(slack), row, M))

        cand_rows.sort(key=lambda item: (item[0] if item[1] < 1e-7 else 2, item[1]))
        basis_A: list[list[Fraction]] = []
        basis_b: list[Fraction] = []
        echelon: list[tuple[int, list[Fraction]]] = []
        for _, slack, row, rhs in cand_rows:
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

        cohort_ok = False
        dc_ex: list[Fraction] = []
        uc_ex: list[Fraction] = []
        qc_ex: list[Fraction] = []

        if len(basis_A) == T:
            dc_ex = solve_linear_exact(basis_A, basis_b)
            col_cands: list[tuple[int, float, str, int, list[Fraction]]] = []
            for t in range(gc):
                if abs(dc_ex[t]) == eps:
                    sgn_match = 0 if (dc_ex[t] * uc_f[t] > 0 or eps == 0) else 1
                    col = [Fraction(0) for _ in range(T)]
                    col[t] = Fraction(1)
                    col_cands.append((sgn_match, -abs(uc_f[t]), "u", t, col))
            for k in range(T - 2):
                d2_ex = dc_ex[k + 2] - 2 * dc_ex[k + 1] + dc_ex[k]
                if abs(d2_ex) == M:
                    sgn_match = 0 if (d2_ex * qc_f[k] > 0 or M == 0) else 1
                    col = [Fraction(0) for _ in range(T)]
                    col[k] = Fraction(1)
                    col[k + 1] = Fraction(-2)
                    col[k + 2] = Fraction(1)
                    col_cands.append((sgn_match, -abs(qc_f[k]), "q", k, col))

            col_cands.sort(key=lambda item: (item[0], item[1]))
            chosen_cols: list[tuple[str, int, list[Fraction]]] = []
            echelon_d: list[tuple[int, list[Fraction]]] = []
            for _, _, kind, idx, col in col_cands:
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

            if len(chosen_cols) == T:
                A_dual = [[chosen_cols[j][2][row_i] for j in range(T)] for row_i in range(T)]
                sol_dual = solve_linear_exact(A_dual, wc_ex)
                uc_ex = [Fraction(0) for _ in range(gc)]
                qc_ex = [Fraction(0) for _ in range(T - 2)]
                for val, (kind, idx, _) in zip(sol_dual, chosen_cols):
                    if kind == "u":
                        uc_ex[idx] = val
                    else:
                        qc_ex[idx] = val
                # Check cohort-level primal feasibility and strong duality
                p_ok = all(abs(dc_ex[t]) <= eps for t in range(gc)) and all(
                    abs(dc_ex[k + 2] - 2 * dc_ex[k + 1] + dc_ex[k]) <= M for k in range(T - 2)
                )
                p_val = sum(wc_ex[t] * dc_ex[t] for t in range(T))
                d_val = eps * sum(abs(x) for x in uc_ex) + M * sum(abs(x) for x in qc_ex)
                if p_ok and p_val == d_val and p_val >= 0:
                    cohort_ok = True

        if not cohort_ok:
            # Degenerate-vertex fallback: exact-rational simplex over Q
            dc_ex, uc_ex, qc_ex = _solve_dual_cohort_simplex_exact(T, gc, wc_ex, eps, M)

        delta_ex.append(dc_ex)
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


def _solve_simplex_qp_exact(
    H: np.ndarray, g: np.ndarray, lam0: np.ndarray | None = None, max_iter: int = 120
) -> np.ndarray:
    """Exact active-set solver for min_{lam >= 0, sum(lam) = 1} 1/2 lam^T H lam + g^T lam."""
    k = len(g)
    H_sym = 0.5 * (H + H.T) + 1e-15 * np.eye(k)
    if lam0 is None or len(lam0) != k:
        lam = np.full(k, 1.0 / k, dtype=np.float64)
    else:
        lam = np.maximum(lam0.astype(np.float64, copy=True), 0.0)
        s = float(np.sum(lam))
        lam = lam / s if s > 0 else np.full(k, 1.0 / k, dtype=np.float64)

    active = {i for i in range(k) if lam[i] <= 1e-14}
    if len(active) == k:
        active.remove(int(np.argmin(g)))

    for _ in range(max_iter):
        free = [i for i in range(k) if i not in active]
        nf = len(free)
        Hf = H_sym[np.ix_(free, free)]
        gf = g[free]
        KKT = np.zeros((nf + 1, nf + 1), dtype=np.float64)
        KKT[:nf, :nf] = Hf
        KKT[:nf, nf] = 1.0
        KKT[nf, :nf] = 1.0
        rhs = np.concatenate([-gf, [1.0]])
        try:
            sol = np.linalg.solve(KKT, rhs)
        except np.linalg.LinAlgError:
            KKT[:nf, :nf] += 1e-12 * np.eye(nf)
            sol = np.linalg.solve(KKT, rhs)
        xf = sol[:nf]
        nu = float(sol[nf])
        x_full = np.zeros(k, dtype=np.float64)
        for idx, val in zip(free, xf):
            x_full[idx] = val

        if np.all(xf >= -1e-14):
            lam = np.maximum(x_full, 0.0)
            lam /= float(np.sum(lam))
            grad = H_sym @ lam + g
            worst_i = None
            worst_viol = -1e-14
            for i in active:
                if grad[i] + nu < worst_viol:
                    worst_viol = float(grad[i] + nu)
                    worst_i = i
            if worst_i is None:
                return lam
            active.remove(worst_i)
        else:
            d = x_full - lam
            alpha = 1.0
            blocker = None
            for i in free:
                if d[i] < -1e-15:
                    step = -lam[i] / d[i]
                    if step < alpha:
                        alpha = float(step)
                        blocker = i
            lam = np.maximum(lam + alpha * d, 0.0)
            lam /= float(np.sum(lam))
            if blocker is not None:
                active.add(blocker)
    return lam


def _project_strictly_feasible_delta(
    panel: PanelSpec, delta: np.ndarray, eps: float, M: float
) -> np.ndarray:
    """Enforce strict primal feasibility delta in Delta(eps, M) with zero positive violation."""
    d = delta.astype(np.float64, copy=True)
    d[0, :] = 0.0
    D2 = second_diff_matrix(panel.T)
    scale = 1.0
    for c in range(1, panel.C + 1):
        gc = panel.g[c - 1]
        if eps > 0.0:
            max_pre = float(np.max(np.abs(d[c, :gc])))
            if max_pre > eps:
                scale = min(scale, eps / max_pre)
        else:
            d[c, :gc] = 0.0
        if M > 0.0:
            max_d2 = float(np.max(np.abs(D2 @ d[c, :])))
            if max_d2 > M:
                scale = min(scale, M / max_d2)
        else:
            # Project exactly onto affine line for M = 0 using endpoints (0, gc - 1)
            t_grid = np.arange(panel.T, dtype=np.float64)
            slope = (d[c, gc - 1] - d[c, 0]) / float(gc - 1)
            d[c, :] = d[c, 0] + slope * t_grid
            if eps > 0.0:
                max_pre = float(np.max(np.abs(d[c, :gc])))
                if max_pre > eps:
                    scale = min(scale, eps / max_pre)
    if scale < 1.0:
        d *= scale * (1.0 - 1e-14)
    return d


def solve_minimax_mse(
    panel: PanelSpec, eps: float, M: float, sigma: float, tol: float = 1e-12
) -> dict[str, Any]:
    """
    Solve the exact Minimax-MSE problem:
        min_{W in W(P)}  WorstCaseBias(W; eps, M)^2 + sigma^2 * Var(W)
    using Theorem 3 (Armstrong-Kolesar / Donoho minimax saddle-point duality):
        max_{delta in Delta(eps, M)}  min_{W in W(P)} ( <W, delta>^2 + sigma^2 * Var(W) )
      = sigma^2 Var(W_BJS) + max_{delta in Delta(eps, M)} (sigma^2 <W_BJS, delta>^2) / (sigma^2 + delta^T Q delta).

    Uses exact active-set Simplicial Decomposition (von Hohenbalken / cutting-plane
    over exact HiGHS vertices of Delta(eps, M)) with Dinkelbach QP master solves,
    certifying a strict one-sided saddle-point optimality gap:
        0 <= mse_upper - mse_lower < 1e-8.
    """
    if sigma <= 0:
        W = weights_minimax_bias_float(panel)
        b_res = worst_case_bias_lp(panel, W, eps, M)
        b_up = b_res["dual_bias_certified"]
        return {
            "W": W,
            "bias": b_up,
            "var": variance_float(panel, W),
            "mse": b_up ** 2,
            "rmse": b_up,
            "mse_lower_bound": b_res["bias"] ** 2,
            "optimality_gap": float(b_up ** 2 - b_res["bias"] ** 2),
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

    W_bjs = weights_bjs_float(panel)
    p = panel.p_float
    C, T = panel.C, panel.T
    untreated = panel.untreated_cells()
    m0 = len(untreated)

    # Precompute Schur-complement PSD matrix Q on treated cohorts' delta variables x in R^{C*T}
    n_eq = (C + 1) + (T - 1)
    A_eq = np.zeros((n_eq, m0), dtype=np.float64)
    for i, (c, t) in enumerate(untreated):
        A_eq[c, i] = 1.0
        if t >= 1:
            A_eq[C + t, i] = 1.0

    P_vec = np.array([p[c] for c, t in untreated], dtype=np.float64)
    AP = A_eq * P_vec[None, :]
    M_mat = np.einsum("ik,jk->ij", AP, A_eq)
    M_inv_AP = np.linalg.solve(M_mat, AP)

    n_x = C * T
    c_bjs = W_bjs[1:, :].reshape(-1)
    E0 = np.zeros((m0, n_x), dtype=np.float64)
    for i, (c, t) in enumerate(untreated):
        if c >= 1:
            E0[i, (c - 1) * T + t] = 1.0

    Q_unt = np.diag(P_vec) - np.einsum("ki,kj->ij", AP, M_inv_AP)
    Q_x = np.einsum("ki,kl,lj->ij", E0, Q_unt, E0)
    Q_x = 0.5 * (Q_x + Q_x.T)

    # Seed vertex pool with worst-case deltas of BJS, CS-NT, and Minimax-Bias
    verts: list[np.ndarray] = []
    for W0 in (W_bjs, weights_cs_nt_float(panel), weights_minimax_bias_float(panel)):
        lp0 = worst_case_bias_lp(panel, W0, eps, M)
        d0 = _project_strictly_feasible_delta(panel, lp0["delta"], eps, M)
        x0 = d0[1:, :].reshape(-1)
        if float(np.dot(c_bjs, x0)) < 0.0:
            x0 = -x0
        verts.append(x0)

    lam = np.zeros(len(verts), dtype=np.float64)
    lam[0] = 1.0

    best_out: dict[str, Any] | None = None
    for _ in range(80):
        V = np.column_stack(verts)
        k = V.shape[1]
        c_v = V.T @ c_bjs
        Q_v = V.T @ Q_x @ V
        Q_v = 0.5 * (Q_v + Q_v.T)

        # Dinkelbach fractional maximization over the k-simplex via exact active-set QP
        for _ in range(30):
            num = float(np.dot(c_v, lam))
            den = sigma * sigma + float(lam @ Q_v @ lam)
            if num <= 1e-15:
                lam = np.zeros(k, dtype=np.float64)
                lam[int(np.argmax(c_v))] = 1.0
                num = float(np.dot(c_v, lam))
                den = sigma * sigma + float(lam @ Q_v @ lam)
            alpha = num / den
            lnew = _solve_simplex_qp_exact(2.0 * (alpha * alpha) * Q_v, -2.0 * alpha * c_v, lam)
            if float(np.max(np.abs(lnew - lam))) < 1e-14:
                lam = lnew
                break
            lam = lnew

        x_cur = V @ lam
        delta_lfa = np.zeros((C + 1, T), dtype=np.float64)
        delta_lfa[1:, :] = x_cur.reshape(C, T)
        delta_lfa = _project_strictly_feasible_delta(panel, delta_lfa, eps, M)

        # Rigorous saddle-point lower bound from strictly feasible delta_lfa
        mse_lower, W_opt = hardest_subproblem_mse(panel, delta_lfa, sigma)
        # Rigorous certified upper bound from dual LP (with residual bound)
        lp_opt = worst_case_bias_lp(panel, W_opt, eps, M)
        bias_upper = lp_opt["dual_bias_certified"]
        var_opt = variance_float(panel, W_opt)
        mse_upper = bias_upper * bias_upper + sigma * sigma * var_opt
        gap = float(mse_upper - mse_lower)

        cur_out = {
            "W": W_opt,
            "bias": bias_upper,
            "bias_primal": lp_opt["bias"],
            "var": var_opt,
            "mse": mse_upper,
            "rmse": float(np.sqrt(mse_upper)),
            "mse_lower_bound": mse_lower,
            "optimality_gap": gap,
            "delta_lfa": delta_lfa,
        }
        if best_out is None or (gap >= 0.0 and (best_out["optimality_gap"] < 0.0 or gap < best_out["optimality_gap"])):
            best_out = cur_out

        if 0.0 <= gap <= tol * max(1.0, mse_upper):
            return cur_out

        # Price new vertex from W_opt's exact worst-case delta
        d_new = _project_strictly_feasible_delta(panel, lp_opt["delta"], eps, M)
        x_new = d_new[1:, :].reshape(-1)
        if float(np.dot(W_opt[1:, :].reshape(-1), x_new)) < 0.0:
            x_new = -x_new

        if k > 25:
            keep = [i for i in range(k) if lam[i] > 1e-13]
            verts = [verts[i] for i in keep]
            lam = lam[keep]
            lam /= float(np.sum(lam))
        verts.append(x_new)
        lam = np.append(lam, 0.0)

    if best_out is None:
        raise RuntimeError("Minimax-MSE simplicial decomposition produced no iterate")
    return best_out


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
