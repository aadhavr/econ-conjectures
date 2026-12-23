# Campaign ECON-004: Specification (`SPEC.md`)

**Status:** Anchor Specification (Post-Audit Clarification Amendment v1.1; see [`DEVIATIONS.md`](DEVIATIONS.md))  
**Campaign:** `econ_004_did_minimax` — Modern Staggered-DiD Worst-Case Bias & Minimax-MSE Showdown

---

## 1. Balanced Staggered-Adoption Panel Model

A panel instance $\mathcal{P} = (T, g, p)$ consists of:
- **Time periods:** $t \in \{0, 1, \dots, T-1\}$ with $T \ge 3$.
- **Cohorts:** $c \in \{0, 1, \dots, C\}$ with $C \ge 1$:
  - Cohort $0$ is the **never-treated** cohort ($g_0 = +\infty$).
  - Treated cohorts $c \in \{1, \dots, C\}$ have strictly increasing adoption times:
    $$2 \le g_1 < g_2 < \dots < g_C \le T - 1.$$
  - **Pre-period count note:** Under 0-indexed time $t \in \{0, \dots, T-1\}$, $g_c \ge 2$ guarantees that every treated cohort has $g_c \ge 2$ pre-treatment periods ($t \in \{0, \dots, g_c - 1\}$) and at least one post-treatment period ($t \in \{g_c, \dots, T-1\}$). (Equivalently, under 1-indexed periods $t \in \{1, \dots, T\}$, this corresponds to $g_c \ge 3$.) Having at least two pre-treatment periods per treated cohort is necessary and sufficient for the pre-trend-bounded smoothness polytope $\Delta(\varepsilon, M)$ to be compact (if a cohort has only 1 pre-period, arbitrary linear trends $\delta_{c,t} = \beta t$ satisfy both bounds, making worst-case bias $+\infty$ for all heterogeneous-ATT-unbiased estimators).
- **Cohort population shares:** $p = (p_0, p_1, \dots, p_C)$ with $p_c > 0$ for all $c$ and $\sum_{c=0}^C p_c = 1$. For exact-rational certification, $p_c \in \mathbb{Q}_{>0}$.

Partition the cell index set $\{0, \dots, C\} \times \{0, \dots, T-1\}$ into:
- **Treated cells:** $\Omega_1 = \{(c, t) : 1 \le c \le C,\; g_c \le t \le T - 1\}$.
- **Untreated cells:** $\Omega_0 = \{(0, t) : 0 \le t \le T - 1\} \cup \{(c, t) : 1 \le c \le C,\; 0 \le t < g_c\}$.

### Cell-Mean Data Generating Process
$$\bar{Y}_{c,t} = \alpha_c + \lambda_t + \delta_{c,t} + \mathbf{1}\{(c,t) \in \Omega_1\}\,\tau_{c,t} + \bar{\varepsilon}_{c,t},$$
where $\alpha_c \in \mathbb{R}$ are cohort fixed effects, $\lambda_t \in \mathbb{R}$ are time fixed effects, $\tau_{c,t} \in \mathbb{R}$ are arbitrary heterogeneous cohort-time ATTs, $\delta_{c,t} \in \mathbb{R}$ are parallel-trends violations ($\delta_{0,t} \equiv 0$), and $\bar{\varepsilon}_{c,t}$ are mean-zero **homoskedastic, serially uncorrelated (i.i.d. across periods and cohorts)** cell-mean sampling errors:
$$\mathrm{Var}(\bar{\varepsilon}_{c,t}) = \frac{\sigma^2}{p_c}, \qquad \mathrm{Cov}(\bar{\varepsilon}_{c,t}, \bar{\varepsilon}_{c',t'}) = 0 \quad ((c,t) \ne (c',t')),$$
where $\sigma^2 = \sigma_{\text{unit}}^2 / N \ge 0$ is the effective noise scale.

*Scope note on sampling errors:* The i.i.d.-across-periods covariance structure matches the benchmark homoskedastic spherical-error setting under which Borusyak, Jaravel & Spiess (2024, Theorem 1) is BLUE. Positive serial correlation across periods shrinks the variance advantage of `BJS` over `CS-NT` and is outside the current RMSE variance formula (noted explicitly in [`PRIOR_AUDIT.md`](PRIOR_AUDIT.md) and [`PROOF.md`](PROOF.md)).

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

## 3. Pre-Trend-Bounded Smoothness Violation Set $\Delta(\varepsilon, M)$

For parameters $\varepsilon \ge 0$ and $M \ge 0$, define the **pre-trend-bounded smoothness set** $\Delta(\varepsilon, M) \subset \mathbb{R}^{(C+1)\times T}$ by:
1. **Never-treated normalization:** $\delta_{0,t} = 0$ for all $t \in \{0, \dots, T-1\}$.
2. **Symmetric pre-trend magnitude bound:**
   $$|\delta_{c,t}| \le \varepsilon \qquad \forall c \in \{1, \dots, C\},\; \forall t \in \{0, \dots, g_c - 1\}.$$
3. **Second-difference smoothness bound ($\Delta^{SD}(M)$, Rambachan & Roth 2023):**
   $$|\delta_{c, t+1} - 2\delta_{c,t} + \delta_{c, t-1}| \le M \qquad \forall c \in \{1, \dots, C\},\; \forall t \in \{1, \dots, T-2\}.$$

**Distinction from pure Rambachan & Roth (2023) $\Delta^{SD}(M)$:**
- Pure Rambachan & Roth (2023) $\Delta^{SD}(M)$ normalizes the event-study reference period to $\delta_{c, g_c - 1} = 0$ and imposes no deterministic pre-period bound $\varepsilon$ (pre-period deviations are inferred from noisy pre-treatment event-study estimates).
- Our set $\Delta(\varepsilon, M)$ is a custom deterministic *pre-trend-bounded smoothness set* combining $|\delta_{c,t}| \le \varepsilon$ ($t < g_c$) with $\Delta^{SD}(M)$. Because every admissible estimator $W \in \mathcal{W}(\mathcal{P})$ is cohort-FE shift-invariant ($\sum_t W_{c,t} = 0$), the symmetric bound $|\delta_{\text{pre}}| \le \varepsilon$ constrains the pre-period range to at most $2\varepsilon$, so admissible linear pre-trend slopes scale as $2\varepsilon / (g_c - 1)$ at $M = 0$.
- For transparency, [`verify.py`](verify.py) and [`PROOF.md`](PROOF.md) also report a sensitivity check against the reference-period-pinned variant $\Delta_{\text{pin}}(\varepsilon, M) := \{\delta \in \Delta(\varepsilon, M) : \delta_{c, g_c - 1} = 0\ \forall c \ge 1\}$.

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
   Equivalently (BJS Theorem 1), $W^{\text{BJS}} = \arg\min_{W \in \mathcal{W}(\mathcal{P})} \mathrm{Var}(W)$ is the unique BLUE under $\delta = 0$ and homoskedastic i.i.d. errors.

4. **`Minimax-Bias`**:
   $$W^{\text{MM-Bias}} \in \arg\min_{W \in \mathcal{W}(\mathcal{P})} \mathrm{WorstCaseBias}(W; \varepsilon, M).$$

5. **`Minimax-MSE`**:
   $$W^{\text{MM-MSE}}(\varepsilon, M, \sigma) = \arg\min_{W \in \mathcal{W}(\mathcal{P})} \left[\mathrm{WorstCaseBias}(W; \varepsilon, M)^2 + \sigma^2\,\mathrm{Var}(W)\right].$$

---

## 5. Risk Functionals

For any $W \in \mathcal{W}(\mathcal{P})$:
- **Bias on $\delta$:** $\mathrm{Bias}(W; \delta) = \sum_{c=1}^C \sum_{t=0}^{T-1} W_{c,t} \delta_{c,t}$.
- **Worst-case bias:** $\mathrm{WorstCaseBias}(W; \varepsilon, M) = \sup_{\delta \in \Delta(\varepsilon, M)} |\mathrm{Bias}(W; \delta)|$.
- **Normalized variance (under i.i.d. errors):** $\mathrm{Var}(W) = \sum_{c=0}^C \sum_{t=0}^{T-1} W_{c,t}^2 / p_c$.
- **Worst-case RMSE:** $\mathrm{RMSE}(W; \varepsilon, M, \sigma) = \sqrt{\mathrm{WorstCaseBias}(W; \varepsilon, M)^2 + \sigma^2\,\mathrm{Var}(W)}$.

---

## 6. Conjecture & Deliverables

1. **Primary Conjecture:** Does
   $$\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M) \le \mathrm{WorstCaseBias}(\text{BJS}; \varepsilon, M)$$
   hold for **every** balanced staggered-adoption panel $\mathcal{P}$ ($T \ge 3$, $2 \le g_1 < \dots < g_C \le T-1$, $p_c > 0$) and all $\varepsilon \ge 0, M \ge 0$, or does a counterexample exist?
   - **If FALSE:** Provide explicit rational panels $(T, g, p, \varepsilon, M)$ and exact-rational (`fractions.Fraction`) primal & dual certificates proving $\mathrm{WorstCaseBias}(\text{CS-NT}) > \mathrm{WorstCaseBias}(\text{BJS})$ with zero floating-point ambiguity, while transparently disclosing the panel dimensions, cohort shares, and relative margins.
   - **If TRUE:** Provide a complete mathematical proof plus exact-rational dual certificates in `PROOF.md`.
2. **RMSE Tradeoff & Search-Selected Showcase Panels** ($\min_c p_c \ge 0.05$, under homoskedastic i.i.d. errors):
   - Panel (a): `CS-NT` loses sharply to `BJS` in worst-case RMSE ($> 2\times$).
   - Panel (b): `BJS` loses sharply to `CS-NT` in worst-case RMSE ($> 2\times$).
   - Panel (c): Bounded pre-trend ($|\delta_{c,t}| \le 0.05$ for $t < g_c$) with compounding post-treatment smoothness drift ($|\Delta^2 \delta| \le 0.03$) flips the expected sign of `BJS`, `CS-NYT`, and `CS-NT` when true $\mathrm{ATT} = +1$, while `Minimax-MSE` stays positive in expectation (disclosing both post-period drift magnitude and sampling SD).
   - 3-Regime RMSE Frontier on $T = 12, g = (4, 7, 10), p = (0.15, 0.35, 0.25, 0.25), \varepsilon = 0.05, M = 0.02$ across $\sigma \in [0.01, 0.50]$.
3. **Publication Chart:** Two-panel flagship figure `fig_econ_004_showdown.png` showing (A) the exact pre-treatment weight mechanism behind Theorem 2 (hidden positive early BJS pre-weights on later cohorts vs. `CS-NT`'s single $-v$ spike at $e=-1$) and (B) the certified 3-regime worst-case RMSE frontier across $\sigma \in [0.01, 0.50]$.
4. **Independent Verification:** Self-contained `verify.py` (safe under `python -O`, dynamically computing status booleans) producing `verification.json` passing all exact-rational checks, `< 1e-11` numerical admissibility checks, and strict one-sided saddle-point optimality checks (`0 <= mse_upper - mse_lower < 1e-8`) across all showcase panels and frontier points, audited by `scripts/check_readme_verification.py`.
