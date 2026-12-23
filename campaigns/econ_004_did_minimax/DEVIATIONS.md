# Campaign ECON-004: Anchor Amendments & Deviations Log (`DEVIATIONS.md`)

Per `AGENTS.md` §2 ("Immutable Specification & Oracle Rule"), any post-initial modification to `SPEC.md` or `oracle.py` must be explicitly documented with exact SHA-256 hashes and mathematical justification confirming that **no constraint, definition, or pass/fail criterion was weakened**.

---

## 1. Commit History Transparency

In initial `research` commit `5dbb5ab`, `SPEC.md`, `oracle.py`, search code, and campaign results were committed together. Accordingly, we do not claim git-verifiable pre-search locking prior to `5dbb5ab`. All post-audit amendments following the external referee review in [`../../ROOT_REVIEW.md`](../../ROOT_REVIEW.md) are logged below.

---

## 2. Amendment v1.1 (Post-Audit Strengthening & Terminology Clarification)

### Anchor SHA-256 Checksum Transition

| File | Commit `5dbb5ab` SHA-256 | Amended v1.1 SHA-256 | Direction of Change |
| :--- | :--- | :--- | :--- |
| `SPEC.md` | `af317bf431a31e26c1a96a87c9543f1bb25b21826a03480df2506cc6899a543c` | `da5a398742856dab4f0601dc66cf347590db9504f85fab72c10d691ae2e3df73` | Terminology & scope clarification; stricter certification deliverable |
| `oracle.py` | `40705edb98a2db9275e9353c63bf3a19ee63bf7566c8a9ca8efcdc4fd828ea7d` | `6a22276824251e8c31fdc46c7414423fa4b2141c39dd4fc31db6fcc8c1c1154d` | Strictly tightened LP tolerances, solver optimality, and exact certifier completeness |
| `fig_econ_004_showdown.png` | `3940417af8d257e29d3dadda11b1df1fd7d314805832a4efd857b3f1e0ee971c` | `68e850c08f86b108d062fe6c0fcfca208a6009594df41d5a240267123f76af49` | Replaced Panel (c) sign-flip chart with referee-proof 2-panel flagship chart |

### Detailed `oracle.py` Amendments (Strictly Tightened — Zero Weakening)
1. **Tightened HiGHS LP Tolerances & Certified Dual Upper Bound (`worst_case_bias_lp`):**
   - *Defect found by referee (`ROOT_REVIEW.md` Major #5):* Default HiGHS tolerances (`1e-7`) under-reported primal bias by $\sim 9 \times 10^{-9}$ on Panel (c), causing `mse_upper - mse_lower = -1.11e-9` and masking a true saddle-point gap of $\ge 1.51 \times 10^{-8}$.
   - *Fix:* Switched to `method="highs-ds"` (dual simplex, fallback `"highs"`) with explicit `primal_feasibility_tolerance = 1e-10`, `dual_feasibility_tolerance = 1e-10`, and `ipm_optimality_tolerance = 1e-12`; tightened strong duality check to `1e-9`; added rigorous analytic dual residual bound `dual_bias_certified = max(total_primal, total_dual + residual_bound)` so `mse_upper` cannot under-report true worst-case MSE.
2. **Upgraded `solve_minimax_mse` to Exact-Master Simplicial Decomposition:**
   - *Defect found by referee (`ROOT_REVIEW.md` Major #5 & #6):* Previous SLSQP + coarse Frank-Wolfe solver left saddle-point gaps above `1e-8` on Panel (c) (`1.51e-8`) and the low-$\sigma$ frontier (`2.0e-6`, `1.8e-7`, `3.4e-8`).
   - *Fix:* Implemented exact active-set simplex QP Dinkelbach master solves inside Simplicial Decomposition over strictly feasible HiGHS vertices of $\Delta(\varepsilon, M)$. All 3 showcase panels and all 9 canonical (plus 50 plotted) frontier points now certify strict one-sided optimality `0 <= mse_upper - mse_lower < 1e-8` (actual gaps in `[1.39e-15, 3.69e-14]`).
3. **Degenerate-Vertex Completeness in `exact_rational_bias_certificate`:**
   - *Defect found by referee (`ROOT_REVIEW.md` Minor #5):* Fast basis extraction could raise on degenerate vertices if float primal/dual bases misaligned.
   - *Fix:* Prioritized complementary-slackness-consistent active constraints and added a pure-`Fraction` two-phase simplex (Bland's rule) fallback `_solve_dual_cohort_simplex_exact`, still 100% independently verified by `verify_bias_certificate_exact`.
4. **Added Pinned-Reference Sensitivity Helper (`worst_case_bias_pinned_lp`):**
   - Added a non-intrusive helper to evaluate $\Delta_{\text{pin}}(\varepsilon, M) = \{\delta \in \Delta(\varepsilon, M) : \delta_{c, g_c - 1} = 0\}$ for sensitivity reporting without altering any core $\Delta(\varepsilon, M)$ definition.

### Detailed `SPEC.md` Amendments (Clarification Only — Mathematical Model Unchanged)
1. **Terminology Clarification (§3):** Renamed $\Delta(\varepsilon, M)$ from "Symmetric Rambachan-Roth (2023)" to "Pre-Trend-Bounded Smoothness Set $\Delta(\varepsilon, M)$", explicitly noting its distinction from pure Rambachan-Roth $\Delta^{SD}(M)$ (which pins $\delta_{c, g_c - 1} = 0$ with no $\varepsilon$ bound) and adding the pinned sensitivity check. The exact mathematical definition of $\Delta(\varepsilon, M)$ is **100% unchanged**.
2. **Error Covariance Disclosure (§1, §5):** Explicitly noted that $\mathrm{Var}(\bar{\varepsilon}_{c,t}) = \sigma^2 / p_c$ assumes homoskedastic, serially uncorrelated (i.i.d.) errors across periods, which favors `BJS` variance relative to positively serially correlated panels.
3. **Deliverable Updates (§6):** Replaced misleading "visually flat" Panel (c) phrasing, noted search-selection of Showcases (a)–(c), updated Deliverable 3 to match the upgraded 2-panel flagship chart (Panel A: Theorem 2 positive-pre-weight mechanism; Panel B: Certified 3-regime RMSE frontier), and tightened Deliverable 4 to require one-sided `0 <= mse_upper - mse_lower < 1e-8` across all showcase panels and frontier points under `python -O`.
