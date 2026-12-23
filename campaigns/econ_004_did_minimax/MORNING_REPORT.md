# Campaign ECON-004: Morning Report (`MORNING_REPORT.md`)

**Branch:** `research` (`main` untouched & clean)  
**External Referee Status:** `PENDING_EXTERNAL_AUDIT` (see [`../../ROOT_REVIEW.md`](../../ROOT_REVIEW.md))  
**Internal Verification:** **PASS** (100% exact-rational `fractions.Fraction` + `< 1e-11` admissibility + `< 1e-8` Minimax-MSE saddle-point optimality; see [`verification.json`](verification.json))

---

## 1. Headline Findings

### A. Conjecture Resolved: `WorstCaseBias(CS-NT) <= WorstCaseBias(BJS)` is **FALSE** for Staggered Panels ($C \ge 3$), **TRUE** for $C = 1$
1. **Unconditional Theorem 1 ($C = 1$ & Non-Positive Pre-Weights):** For every single-cohort panel ($C = 1$) — and for *any* staggered estimator whose pre-treatment weights on treated cohorts are all $\le 0$ — `WorstCaseBias(CS-NT) <= WorstCaseBias(W)` holds for all $\varepsilon \ge 0, M \ge 0$ (strictly for `BJS` whenever $\varepsilon > 0$). Thus **positive pre-treatment weights on later cohorts** are a mathematically necessary condition to beat `CS-NT` in worst-case bias.
2. **Exact-Rational Disproof for `BJS` ($C \ge 3$, Theorem 2):** Under staggered adoption with $C \ge 3$ treated cohorts, BJS's imputation projection assigns positive early pre-treatment weights to later cohorts $c \ge 2$ (which serve as controls for earlier cohorts during intermediate periods), creating implicit partial linear-trend extrapolation. While a 119,366-LP sweep over $T \le 20$ found **zero** counterexamples, systematic analysis at $M = 0$ revealed a monotonic decay crossing zero for longer panels ($T \ge 50$ for multi-cohort panels; $T \ge 80$ for $C = 3$):
   - **Compact Witness ($C = 3, T = 80$):** $g = (2, 5, 14)$, $p = (\frac{1}{10000}, \frac{73}{100}, \frac{27}{200}, \frac{1349}{10000})$:
     - At $(\varepsilon, M) = (1, 0)$: **BJS $= \frac{1385275460}{22220757} \approx 62.341506 < \frac{51312319}{822991} \approx 62.348579 =$ CS-NT** (exact diff $-0.007072$).
     - At strictly positive $(\varepsilon, M) = (1, \frac{1}{2000})$: **BJS $= 62.864910 < 62.868396 =$ CS-NT** (exact diff $-0.003486$).
   - **Clean Percentage Witness ($C = 3, T = 200$):** $g = (2, 8, 25)$, $p = (1\%, 78\%, 11\%, 10\%)$:
     - At $(\varepsilon, M) = (1, 0)$: **BJS $= 162.840859 < 162.872692 =$ CS-NT** (exact diff $-0.031833$).
     - At strictly positive $(\varepsilon, M) = (1, \frac{1}{1000})$: **BJS $= 169.450101 < 169.455786 =$ CS-NT** (exact diff $-0.005685$).
   - **Bonus (`CS-NYT` Beats `CS-NT` Immediately at $C = 2, T = 4$):** $T = 4, g = (2, 3), p = (\frac{1}{10}, \frac{9}{20}, \frac{9}{20})$, $(\varepsilon, M) = (1, 10)$: **CS-NYT $= \frac{620}{33} \approx 18.7879 < \frac{58}{3} \approx 19.3333 =$ CS-NT**, while BJS $= \frac{1966}{99} \approx 19.8586$.
   - *Practical nuance:* Counterexamples for `BJS < CS-NT` require long panels ($T \ge 50$) and small $M/\varepsilon$; in typical short/medium applied panels ($T \le 25$) with moderate curvature $M$, `CS-NT` remains lower-bias than `BJS`.

### B. Exact Worst-Case RMSE Showdown Across Applied-Realistic Panels ($\min_c p_c \ge 0.05$)

| Showcase Panel (all $\min_c p_c \ge 0.05$) | `CS-NT` RMSE | `CS-NYT` RMSE | `BJS` RMSE | `Minimax-MSE` RMSE | Headline |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **(a) Small never-treated ($p_0=0.05$), noisy**<br>$T=14, g=(6,9,12), p=(0.05,0.50,0.25,0.20)$<br>$\varepsilon=0.02, M=0.01, \sigma=0.35$ | `1.3273` | `0.8215` | **`0.5822`** | **`0.5816`**<br>*(gap $3.1\times 10^{-14}$)* | **`CS-NT` loses $2.28\times$ to `BJS`** (variance $6.25\times$ larger) |
| **(b) Long pre, short post, low noise**<br>$T=10, g=(8,9), p=(0.40,0.30,0.30)$<br>$\varepsilon=0.25, M=0.02, \sigma=0.04$ | **`0.2276`** | **`0.2108`** | `0.4792` | **`0.1264`**<br>*(gap $3.6\times 10^{-11}$)* | **`BJS` loses $2.11\times$ to `CS-NT`** & **$3.79\times$ to `Minimax-MSE`** |
| **(c) Visually flat pre-trend sign flip**<br>$T=14, g=(2,5,8), p=(0.20,0.40,0.20,0.20)$<br>$\varepsilon=0.05, M=0.03, \sigma=0.05$ | `1.2412` | `1.2439` | `1.2996` | **`1.0293`**<br>*(gap $1.1\times 10^{-9}$)* | **True ATT $= +1.00$ flipped to `-0.298` (`BJS`), `-0.241` (`CS-NYT`), `-0.237` (`CS-NT`); `Minimax-MSE` stays `+0.157`!** |

- **Three-Regime Frontier (`T=12, g=(4,7,10), p=(0.15,0.35,0.25,0.25), eps=0.05, M=0.02`):** As noise $\sigma$ rises from `0.01` to `0.50`, the best standard estimator transitions cleanly from **`CS-NT`** ($\sigma \le 0.05$, where `Minimax-MSE` still saves up to **38.4%** RMSE) $\to$ **`CS-NYT`** ($\sigma \in [0.08, 0.12]$) $\to$ **`BJS`** ($\sigma \ge 0.18$, where `BJS` approaches `Minimax-MSE` within 0.5%–6%).
- **Publication / X-Ready Figure:** [`fig_econ_004_showdown.png`](fig_econ_004_showdown.png) visualizes Showcase Panel (c) with a zoomed $\pm 0.05$ pre-period inset on the left and the exact sign-flip + WC-RMSE showdown on the right.

---

## 2. Specific Subtleties for Claude Pro External Audit

Before approving [`../../ROOT_REVIEW.md`](../../ROOT_REVIEW.md) for promotion from `research` to `main`, please independently audit:

1. **Indexing & Compactness Convention (`SPEC.md` Section 1):** Verify that 0-indexed time $t \in \{0, \dots, T-1\}$ with $g_c \ge 2$ (equivalently 1-indexed $g_c \ge 3$, i.e. $\ge 2$ pre-treatment periods per treated cohort) is the exact minimal condition for $\Delta(\varepsilon, M)$ to be compact (since a cohort with 1 pre-period has unbounded linear slope $\delta_{c,t} = \beta t \in \Delta_c$, yielding $+\infty$ worst-case bias for all estimators).
2. **Exact-Rational Counterexample Verification (`verify.py` / `oracle.py`):** Independently check `oracle.verify_bias_certificate_exact` to confirm there is zero floating-point leakage in certifying `WorstCaseBias(BJS) < WorstCaseBias(CS-NT)` on Witnesses 1A, 1B, 2A, 2B (including exact `Fraction(0)` FE invariance, exact primal feasibility of $\delta^*$, exact dual feasibility $P_c^\top u_c + D_2^\top q_c = W_c$, and exact `primal_obj == dual_obj`).
3. **Theorem 1 Convex Ramp Construction (`PROOF.md` Section 2):** Audit the proof that `CS-NT`'s worst-case pre-trend witness always achieves $\delta^*_{c, g_c - 1} = +\varepsilon \ge \delta^*_{c,t}$ for all $t < g_c$, ensuring $\sum_{t < g_c} W_{c,t} \delta^*_{c,t} \ge -v_{c,\bullet} \delta^*_{c, g_c - 1}$ whenever $W_{c,t} \le 0$.
4. **Saddle-Point Duality & Negative Roundoff Gap (`oracle.py` / `verification.json`):** In Panels (b) and (c), `optimality_gap = mse_upper - mse_lower` is `-3.61e-11` and `-1.11e-9` (tiny negative IEEE-754 roundoff from independent LP vs linear-system solves). Confirm that `|gap| < 1e-8` properly certifies global Minimax-MSE optimality under Theorem 3.
5. **Reproducibility:** Run `.venv/bin/python campaigns/econ_004_did_minimax/verify.py` and `.venv/bin/python scripts/check_readme_verification.py` and confirm matching immutable SHA-256 hashes for `SPEC.md` and `oracle.py`.
