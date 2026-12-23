# Campaign ECON-004: Specification (`SPEC.md`)

**Status:** Immutable Anchor Specification  
**Campaign:** `econ_004_did_minimax` — Modern Staggered-DiD Worst-Case Bias & Minimax-MSE Showdown

---

## 1. Balanced Staggered-Adoption Panel Model

A panel instance $\mathcal{P} = (T, g, p)$ consists of:
- **Time periods:** $t \in \{0, 1, \dots, T-1\}$ with $T \ge 3$.
- **Cohorts:** $c \in \{0, 1, \dots, C\}$ with $C \ge 1$:
  - Cohort $0$ is the **never-treated** cohort ($g_0 = +\infty$).
  - Treated cohorts $c \in \{1, \dots, C\}$ have strictly increasing adoption times:
    $$2 \le g_1 < g_2 < \dots < g_C \le T - 1.$$
  - **Pre-period count note:** Under 0-indexed time $t \in \{0, \dots, T-1\}$, $g_c \ge 2$ guarantees that every treated cohort has $g_c \ge 2$ pre-treatment periods ($t \in \{0, \dots, g_c - 1\}$) and at least one post-treatment period ($t \in \{g_c, \dots, T-1\}$). (Equivalently, under 1-indexed periods $t \in \{1, \dots, T\}$, this corresponds to $g_c \ge 3$.) Having at least two pre-treatment periods per treated cohort is necessary and sufficient for the symmetric Rambachan-Roth polytope $\Delta(\varepsilon, M)$ to be compact (if a cohort has only 1 pre-period, arbitrary linear trends $\delta_{c,t} = \beta t$ satisfy the pre-trend and second-difference bounds, making worst-case bias $+\infty$ for all heterogeneous-ATT-unbiased estimators).
- **Cohort population shares:** $p = (p_0, p_1, \dots, p_C)$ with $p_c > 0$ for all $c$ and $\sum_{c=0}^C p_c = 1$. For exact-rational certification, $p_c \in \mathbb{Q}_{>0}$.

Partition the cell index set $\{0, \dots, C\} \times \{0, \dots, T-1\}$ into:
- **Treated cells:** $\Omega_1 = \{(c, t) : 1 \le c \le C,\; g_c \le t \le T - 1\}$.
- **Untreated cells:** $\Omega_0 = \{(0, t) : 0 \le t \le T - 1\} \cup \{(c, t) : 1 \le c \le C,\; 0 \le t < g_c\}$.

### Cell-Mean Data Generating Process
$$\bar{Y}_{c,t} = \alpha_c + \lambda_t + \delta_{c,t} + \mathbf{1}\{(c,t) \in \Omega_1\}\,\tau_{c,t} + \bar{\varepsilon}_{c,t},$$
where $\alpha_c \in \mathbb{R}$ are cohort fixed effects, $\lambda_t \in \mathbb{R}$ are time fixed effects, $\tau_{c,t} \in \mathbb{R}$ are arbitrary heterogeneous cohort-time ATTs, $\delta_{c,t} \in \mathbb{R}$ are parallel-trends violations ($\delta_{0,t} \equiv 0$), and $\bar{\varepsilon}_{c,t}$ are mean-zero independent cell-mean sampling errors with homoskedastic unit-level variance:
$$\mathrm{Var}(\bar{\varepsilon}_{c,t}) = \frac{\sigma^2}{p_c},$$
where $\sigma^2 = \sigma_{\text{unit}}^2 / N \ge 0$ is the effective noise scale.

---

## 2. Target Estimand & Admissible Linear Estimators

The target estimand is the **overall post-treatment ATT** (equal weight per treated unit-period observation, matching both Callaway & Sant'Anna 2021 `simple` overall ATT and Borusyak, Jaravel & Spiess 2024 default overall ATT):
$$\theta = \sum_{(c,t) \in \Omega_1} v_{c,t}\,\tau_{c,t}, \qquad v_{c,t} = \frac{p_c}{S_1}, \qquad S_1 = \sum_{c=1}^C p_c (T - g_c).$$

A linear estimator $\hat{\theta}(W) = \sum_{c=0}^C \sum_{t=0}^{T-1} W_{c,t} \bar{Y}_{c,t}$ belongs to the **admissible class** $\mathcal{W}(\mathcal{P})$ iff:
1. **Exact heterogeneous-ATT unbiasedness:** $W_{c,t} = v_{c,t}$ for all $(c,t) \in \Omega_1$.
2. **Cohort FE invariance:** $\sum_{t=0}^{T-1} W_{c,t} = 0$ for all $c \in \{0, \dots, C\}$.
3. **Time FE invariance:** $\sum_{c=0}^{C} W_{c,t} = 0$ for all $t \in \{0, \dots, T-1\}$.

In floating-point verification, all three constraints plus a randomized $(\alpha, \lambda, \tau)$ DGP test must hold to strictly $< 10^{-11}$. In exact-rational verification, all three constraints must equal `Fraction(0)` identically.

---

## 3. Symmetric Rambachan-Roth (2023) Parallel-Trends Violation Set

For parameters $\varepsilon \ge 0$ and $M \ge 0$, define $\Delta(\varepsilon, M) \subset \mathbb{R}^{(C+1)\times T}$ by:
1. **Never-treated normalization:** $\delta_{0,t} = 0$ for all $t \in \{0, \dots, T-1\}$.
2. **Symmetric bounded pre-trends (no artificial zero-pin at $g_c - 1$):**
   $$|\delta_{c,t}| \le \varepsilon \qquad \forall c \in \{1, \dots, C\},\; \forall t \in \{0, \dots, g_c - 1\}.$$
3. **Second-difference smoothness bound ($\Delta^{SD}(M)$):**
   $$|\delta_{c, t+1} - 2\delta_{c,t} + \delta_{c, t-1}| \le M \qquad \forall c \in \{1, \dots, C\},\; \forall t \in \{1, \dots, T-2\}.$$

---

## 4. Estimators Under Comparison

All estimators target the exact same estimand $\theta$:

1. **`CS-NT`** (Callaway & Sant'Anna 2021 — Never-Treated; algebraically identical to Sun & Abraham 2021 on balanced panels with never-treated control):
   $$\widehat{\mathrm{ATT}}^{\text{CS-NT}}_{c,t} = (\bar{Y}_{c,t} - \bar{Y}_{c, g_c - 1}) - (\bar{Y}_{0,t} - \bar{Y}_{0, g_c - 1}), \qquad \hat{\theta}_{\text{CS-NT}} = \sum_{(c,t) \in \Omega_1} v_{c,t}\,\widehat{\mathrm{ATT}}^{\text{CS-NT}}_{c,t}.$$

2. **`CS-NYT`** (Callaway & Sant'Anna 2021 — Not-Yet-Treated):
   For each $(c,t) \in \Omega_1$, let $\mathcal{N}(t) = \{c' \in \{0, \dots, C\} : g_{c'} > t\}$ and $P_{\mathcal{N}(t)} = \sum_{c' \in \mathcal{N}(t)} p_{c'}$. Then:
   $$\widehat{\mathrm{ATT}}^{\text{CS-NYT}}_{c,t} = (\bar{Y}_{c,t} - \bar{Y}_{c, g_c - 1}) - \sum_{c' \in \mathcal{N}(t)} \frac{p_{c'}}{P_{\mathcal{N}(t)}}(\bar{Y}_{c', t} - \bar{Y}_{c', g_c - 1}), \qquad \hat{\theta}_{\text{CS-NYT}} = \sum_{(c,t) \in \Omega_1} v_{c,t}\,\widehat{\mathrm{ATT}}^{\text{CS-NYT}}_{c,t}.$$

3. **`BJS`** (Borusyak, Jaravel & Spiess 2024 — Imputation DiD):
   Fit cohort-size-weighted TWFE OLS on $\Omega_0$:
   $$(\hat{\alpha}, \hat{\lambda}) \in \arg\min_{\alpha, \lambda} \sum_{(c,t) \in \Omega_0} p_c (\bar{Y}_{c,t} - \alpha_c - \lambda_t)^2, \qquad \hat{\theta}_{\text{BJS}} = \sum_{(c,t) \in \Omega_1} v_{c,t}(\bar{Y}_{c,t} - \hat{\alpha}_c - \hat{\lambda}_t).$$
   Equivalently (BJS Theorem 1), $W^{\text{BJS}} = \arg\min_{W \in \mathcal{W}(\mathcal{P})} \mathrm{Var}(W)$ is the unique BLUE under $\delta = 0$.

4. **`Minimax-Bias`**:
   $$W^{\text{MM-Bias}} \in \arg\min_{W \in \mathcal{W}(\mathcal{P})} \mathrm{WorstCaseBias}(W; \varepsilon, M).$$

5. **`Minimax-MSE`**:
   $$W^{\text{MM-MSE}}(\varepsilon, M, \sigma) = \arg\min_{W \in \mathcal{W}(\mathcal{P})} \left[\mathrm{WorstCaseBias}(W; \varepsilon, M)^2 + \sigma^2\,\mathrm{Var}(W)\right].$$

---

## 5. Risk Functionals

For any $W \in \mathcal{W}(\mathcal{P})$:
- **Bias on $\delta$:** $\mathrm{Bias}(W; \delta) = \sum_{c=1}^C \sum_{t=0}^{T-1} W_{c,t} \delta_{c,t}$.
- **Worst-case bias:** $\mathrm{WorstCaseBias}(W; \varepsilon, M) = \sup_{\delta \in \Delta(\varepsilon, M)} |\mathrm{Bias}(W; \delta)|$.
- **Normalized variance:** $\mathrm{Var}(W) = \sum_{c=0}^C \sum_{t=0}^{T-1} W_{c,t}^2 / p_c$.
- **Worst-case RMSE:** $\mathrm{RMSE}(W; \varepsilon, M, \sigma) = \sqrt{\mathrm{WorstCaseBias}(W; \varepsilon, M)^2 + \sigma^2\,\mathrm{Var}(W)}$.

---

## 6. Conjecture & Deliverables

1. **Primary Conjecture:** Does
   $$\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M) \le \mathrm{WorstCaseBias}(\text{BJS}; \varepsilon, M)$$
   hold for **every** balanced staggered-adoption panel $\mathcal{P}$ ($T \ge 3$, $2 \le g_1 < \dots < g_C \le T-1$, $p_c > 0$) and all $\varepsilon \ge 0, M \ge 0$, or does a counterexample exist?
   - **If FALSE:** Provide an explicit rational panel $(T, g, p, \varepsilon, M)$ and exact-rational (`fractions.Fraction`) primal & dual certificates proving $\mathrm{WorstCaseBias}(\text{CS-NT}) > \mathrm{WorstCaseBias}(\text{BJS})$ with zero floating-point ambiguity.
   - **If TRUE:** Provide a complete mathematical proof plus exact-rational dual certificates in `PROOF.md`.
2. **RMSE Tradeoff & Applied-Realistic Showcase Panels** ($\min_c p_c \ge 0.05$):
   - Panel (a): `CS-NT` loses sharply to `BJS` in worst-case RMSE.
   - Panel (b): `BJS` loses sharply to `CS-NT` in worst-case RMSE.
   - Panel (c): Visually flat adversary pre-trend ($|\delta_{c,t}| \le 0.05$ for all $t < g_c$) flips the sign of a standard modern DiD estimator when true $\mathrm{ATT} = +1$.
3. **Publication Chart:** Two-panel figure `fig_econ_004_showdown.png` showing the visually flat pre-trend (left) and post-treatment divergence across `CS-NT`, `CS-NYT`, `BJS`, and `Minimax-MSE` (right).
4. **Independent Verification:** Self-contained `verify.py` producing `verification.json` passing all exact-rational and `< 1e-11` numerical checks, audited by `scripts/check_readme_verification.py`.
