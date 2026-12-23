# Campaign ECON-004: Morning Report (`MORNING_REPORT.md`)

**Branch:** `research` (`main` untouched & clean)  
**External Referee Status:** `PENDING_EXTERNAL_AUDIT` (revised in full response to [`../../ROOT_REVIEW.md`](../../ROOT_REVIEW.md); ready for re-audit)  
**Internal Verification:** **PASS** under `python -O` via `make all` (100% exact-rational `fractions.Fraction` + `< 1e-11` admissibility + strict one-sided `0 <= mse_upper - mse_lower < 1e-8` across all showcases and all **52** plotted frontier points; byte-for-byte reproducible [`verification.json`](verification.json) and [`fig_econ_004_showdown.png`](fig_econ_004_showdown.png); see [`DEVIATIONS.md`](DEVIATIONS.md), [`HANDCHECKS.md`](HANDCHECKS.md), [`LIMITS.md`](LIMITS.md))

---

## 1. Headline Findings

### A. Conjecture Resolved: `DISPROVED_BY_EXACT_RATIONAL_C3_WITNESSES__PROVED_FOR_NONPOS_PREWEIGHTS_AND_C1`
1. **Theorem 1 — Non-Positive Pre-Weight Dominance of `CS-NT` & $C = 1$ Dominance Over `BJS`:** For *any* admissible estimator whose pre-treatment weights on treated cohorts are all $\le 0$, $\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M) \le \mathrm{WorstCaseBias}(W; \varepsilon, M)$ for all $\varepsilon, M \ge 0$. At $C = 1$, Cauchy-Schwarz yields uniform `BJS` pre-weights $W^{\text{BJS}}_{1,t} = -v_{1,\bullet}/g_1 < 0$, so `CS-NT` $<$ `BJS` strictly for all $\varepsilon > 0$. **Important clarifications:**
   - Theorem 1 requires a strictly positive pre-treatment weight on *some* treated cohort ($W_{c,t} > 0$ for some $c \in \{1, \dots, C\}, t < g_c$) — not necessarily on *later* cohorts.
   - `CS-NT` is **not** minimax-bias optimal even at $C = 1$: `Minimax-Bias` (which places a positive pre-weight at $t = g_1 - 2$) strictly beats `CS-NT` (e.g., $T = 3, g = (2), \varepsilon = 1, M = \frac{1}{10}$: exact `Minimax-Bias` $= \frac{1}{10} < \frac{21}{10} =$ `CS-NT` $< \frac{31}{10} =$ `BJS`).
2. **Theorem 2 — Exact-Rational $C = 3$ Disproof of Universal `WorstCaseBias(CS-NT) <= WorstCaseBias(BJS)` (with Full Practical-Margin & Pinned-Sensitivity Disclosures):** Under staggered adoption, `BJS`'s imputation projection **can generate** strictly positive early pre-treatment weights on later cohorts $c \ge 2$ (which serve as controls for earlier cohorts during intermediate periods; note this is not universal — e.g., at $T = 6, g = (2, 4), p = (0.49, 0.01, 0.50)$, Cohort 2's exact BJS pre-weights are all strictly negative, verified in `verify.py`). On long, skewed $C = 3$ panels at $M = 0$ and small $M > 0$, Cohort 2+3 bias reductions overtake Cohort 1's $+v_{1,\bullet}\varepsilon$ penalty (exact cohort decompositions certified in `verify.py` / `verification.json`):
   - **Witness 1A ($C = 3, T = 80, M = 0$):** $g = (2, 5, 14)$, $p = (0.01\%, 73\%, 13.5\%, 13.49\%)$, $\varepsilon = 1$:
     - Exact **BJS $= \frac{1385275460}{22220757} \approx 62.341506 < \frac{51312319}{822991} \approx 62.348579 =$ CS-NT** (diff $-0.007072$, relative margin **$-0.0113\%$**).
   - **Witness 1B ($C = 3, T = 80, M = \frac{1}{2000}$):** Same panel, $M/\varepsilon = 5 \times 10^{-4}$:
     - Exact **BJS $= 62.864910 < 62.868396 =$ CS-NT** (diff $-0.003486$, relative margin **$-0.0055\%$**).
   - **Witness 2A ($C = 3, T = 200, M = 0$):** $g = (2, 8, 25)$, $p = (1\%, 78\%, 11\%, 10\%)$, $\varepsilon = 1$:
     - Exact **BJS $= 162.840859 < 162.872692 =$ CS-NT** (diff $-0.031833$, relative margin **$-0.0195\%$**).
   - **Witness 2B ($C = 3, T = 200, M = \frac{1}{1000}$):** Same panel, $M/\varepsilon = 10^{-3}$:
     - Exact **BJS $= 169.450101 < 169.455786 =$ CS-NT** (diff $-0.005685$, relative margin **$-0.0034\%$**).
   - **Witness 3 (`CS-NYT` Beats `CS-NT` at $C = 2, T = 4$):** $g = (2, 3), p = (\frac{1}{10}, \frac{9}{20}, \frac{9}{20})$, $(\varepsilon, M) = (1, 10)$:
     - Exact **CS-NYT $= \frac{620}{33} \approx 18.7879 < \frac{58}{3} \approx 19.3333 =$ CS-NT** (diff $-0.5455$, relative **$-2.8213\%$**).
   - **Explicit Economic & Scope Disclosures:**
     - Witnesses 1A/1B/2A/2B are **mathematically decisive disproofs** of the universal conjecture, but their economic margins are tiny ($0.003\%$–$0.020\%$), occurring only at extreme shares ($p_0 = 0.01\%$–$1\%$; dominant cohort $73\%$–$78\%$), long horizons ($T = 80, 200$), and tiny $M/\varepsilon \le 10^{-3}$.
     - **Open Conjecture 1 ($C = 2$):** The $C = 2$ case ($M = 0$ and $M > 0$) is explicitly downgraded to an unproven open conjecture (the earlier flawed `-W_{2,2} <= v_1` premise has been removed). Extension to arbitrary $C > 3$ is not claimed or proved here.
     - **Empirical Search Observation (not a theorem):** 119,366 LP evaluations in [`search_results.json`](search_results.json) across $T \le 20$ found zero `BJS < CS-NT` instances.
     - **Pinned-Reference Sensitivity ($\delta_{c, g_c - 1} = 0$):** $\Delta(\varepsilon, M)$ is a pre-trend-bounded smoothness set, distinct from pure Rambachan-Roth $\Delta^{SD}(M)$. Under reference-pinned $\Delta_{\text{pin}}(\varepsilon, M)$, Theorem 1 still holds and $M = 0$ biases halve identically (Witnesses 1A & 2A survive), **but Witnesses 1B and 2B reverse sign at their stated $M$** (`BJS - CS-NT = +5.0e-5` and `+1.0e-2`), persisting only at $M/2$ via an exact $1/2$ rescaling of the symmetric problem (not independent robustness). Fixed-estimator **bias orderings** on Showcases (a)–(c) and the Frontier panel remain unchanged, while **RMSE metrics shift**: pinned Panel (b) `BJS/CS-NT` RMSE drops from `2.11x` to **`1.74x`** (below `SPEC.md`'s unpinned `2x` bar) and frontier crossovers shift from `0.067 / 0.174` to **`0.073 / 0.127`**.

### B. Certified Worst-Case RMSE Showdown (Search-Selected Panels, $\min_c p_c \ge 0.05$, Homoskedastic i.i.d. Errors)

*Fixed estimators (`CS-NT`, `CS-NYT`, `BJS`, `Minimax-Bias`) are exact-rationally certified in `fractions.Fraction`; `Minimax-MSE` is float64 saddle-point certified (`0 <= mse_upper - mse_lower < 1e-8`).*

| Showcase Panel (search-selected, $\min_c p_c \ge 0.05$) | `CS-NT` RMSE | `CS-NYT` RMSE | `BJS` RMSE | `Minimax-MSE` RMSE | Headline |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **(a) Small never-treated ($p_0=0.05$), noisy**<br>$T=14, g=(6,9,12), p=(0.05,0.50,0.25,0.20)$<br>$\varepsilon=0.02, M=0.01, \sigma=0.35$ | `1.3273` | `0.8215` | **`0.5822`** | **`0.5816`**<br>*(gap $+1.39\times 10^{-15}$)* | **`CS-NT` loses $2.28\times$ to `BJS`** (variance $6.25\times$ larger under i.i.d. errors) |
| **(b) Long pre, short post, low noise**<br>$T=10, g=(8,9), p=(0.40,0.30,0.30)$<br>$\varepsilon=0.25, M=0.02, \sigma=0.04$ | **`0.2276`** | **`0.2108`** | `0.4792` | **`0.1264`**<br>*(gap $+1.43\times 10^{-15}$)* | **`BJS` loses $2.11\times$ to `CS-NT`** & **$3.79\times$ to `Minimax-MSE`** |
| **(c) Bounded pre-trend ($|\delta_{\text{pre}}|\le 0.05$) with compounding post-drift (max $|\delta|=3.59$)**<br>$T=14, g=(2,5,8), p=(0.20,0.40,0.20,0.20)$<br>$\varepsilon=0.05, M=0.03, \sigma=0.05$ | `1.2412` | `1.2439` | `1.2996` | **`1.0293`**<br>*(gap $+3.69\times 10^{-14}$)* | Curvature floor alone is `0.73`. Under $-\delta^*_{\text{BJS}}$ (true ATT $= +1$), expected estimates are `-0.298` (`BJS`), `-0.241` (`CS-NYT`), `-0.237` (`CS-NT`), vs. `+0.157` in expectation for `Minimax-MSE` (**large sampling SD `0.540`**) |

- **Certified 3-Regime RMSE Frontier (`T=12, g=(4,7,10), p=(0.15,0.35,0.25,0.25), eps=0.05, M=0.02`, i.i.d. errors):** Exact standard-estimator crossovers at $\sigma = 0.0670$ (`CS-NT` $\to$ `CS-NYT`) and $\sigma = 0.1739$ (`CS-NYT` $\to$ `BJS`). At $\sigma = 0.01$, `Minimax-MSE` saves **38.4%** RMSE vs. `CS-NT`; at $\sigma \ge 0.18$, `BJS` approaches `Minimax-MSE` within **$0.5\%$–$6.3\%$** (`6.26%` at $\sigma = 0.18$, `0.50%` at $\sigma = 0.50$). **All 52 plotted frontier points (including the 9 canonical grid nodes)** are certified in both `verify.py` and `make_figure.py` to strict one-sided `0 <= mse_upper - mse_lower < 1e-8` (actual max gap `+1.88e-14`).
- **Upgraded Referee-Proof Flagship Figure:** [`fig_econ_004_showdown.png`](fig_econ_004_showdown.png) replaces the old Panel (c) sign-flip chart with (A) the exact pre-treatment weight mechanism behind Theorem 2 (Cohort 3 of Witness 1A showing hidden positive BJS pre-weights `+0.224, +0.032` vs. `CS-NT`'s `-0.117` spike at `e=-1`) and (B) the certified 3-regime worst-case RMSE frontier.

---

## 2. Summary of Resolved External Referee Objections (`ROOT_REVIEW.md`)

| Referee Objection | Resolution |
| :--- | :--- |
| **Major #1** (`C=1` optimality overclaim) | Renamed Theorem 1 strictly to Non-Positive Pre-Weight Dominance of `CS-NT` (and $C=1$ Dominance Over `BJS`); explicitly proved & verified `Minimax-Bias < CS-NT` at $C=1$; added one-line Cauchy-Schwarz BJS uniform-weight derivation. |
| **Major #2** ("later cohorts" overclaim) | Corrected to positive pre-weight on *some* treated cohort (noting `BJS`/`CS-NYT` place them on later cohorts while `Minimax-Bias` places them on Cohort 1 too). |
| **Major #3** (flawed $C=2$ proof) | Removed flawed `-W_{2,2} <= v_1` premise (citing the referee's $T=6, g=(2,4)$ counterexample) and downgraded $C=2$ ($M=0, M>0$) to explicit **Open Conjecture 1**. |
| **Major #4** (verdict overclaim) | Replaced with exact non-overclaiming `DISPROVED_BY_EXACT_RATIONAL_C3_WITNESSES__PROVED_FOR_NONPOS_PREWEIGHTS_AND_C1`; removed universal $C \ge 3$ / $C > 3$ claims. |
| **Major #5 & #6** (LP tolerances, negative gap, uncertified frontier) | Logged `oracle.py` amendment in [`DEVIATIONS.md`](DEVIATIONS.md); tightened HiGHS to `1e-10`/`1e-12` with certified dual residual upper bound; upgraded solver to exact-master Simplicial Decomposition; enforced one-sided `0 <= mse_upper - mse_lower < 1e-8` on Panels (a)–(c) and all 9/50 frontier points (max gap `+3.69e-14`); fixed `0.5%–6.3%` wording. |
| **Major #7** (economically null margins) | Explicitly disclosed relative margins (`0.003%–0.020%`), extreme shares (`p_0 = 0.01%–1%`, max share `73%–78%`), $T = 80, 200$, and $M/\varepsilon \le 10^{-3}$ across `PROOF.md`, `MORNING_REPORT.md`, `README.md`, `verification.json`, and Panel A of the figure. |
| **Major #8** (unreproducible claims) | Deleted unreproducible $T=300/400$ $\min p \ge 0.05$ claims, "monotonic decay crossing zero", and heuristic "$T \ge 50$ / $T \le 25$" assertions; cited only reproducible `search_results.json` ($T \le 20$). |
| **Major #9** (Rambachan-Roth drift) | Clarified $\Delta(\varepsilon, M)$ as a *pre-trend-bounded smoothness set* distinct from pure RR $\Delta^{SD}(M)$ in `SPEC.md`, `PRIOR_AUDIT.md`, `PROOF.md`; added & verified pinned $\delta_{g-1}=0$ sensitivity check at $M=0$ and $M>0$. |
| **Major #10** (misleading Panel (c)) | Replaced Panel (c) figure with new 2-panel flagship chart; reworded Panel (c) in text to disclose `-3.59` post-drift, `0.73` curvature floor, and `SD = 0.540` on `Minimax-MSE`. |
| **Re-audit B1–B5 & Polish (`7da87e7`)** | **B1:** Explicitly disclosed pinned $\delta_{g-1}=0$ sign reversals of 1B/2B at stated $M$ (exact $1/2$ rescaling at $M/2$), restricted "unchanged" to bias orderings, and reported pinned Panel (b) RMSE `1.74x` & crossovers `0.073 / 0.127`. **B2:** Changed "naturally" $\to$ "can generate" with exact $T=6, g=(2,4), p=(0.49, 0.01, 0.50)$ non-positive example verified in `verify.py`. **B3:** Added exact-`Fraction` cohort-by-cohort decomposition checks for 1A & 2A directly in `verify.py`. **B4:** Certified all **52** plotted frontier points in both `verify.py` and `make_figure.py`, updated figure text to "52", and added unpinned-set footnote for $M>0$ witnesses. **B5 & Polish:** Added [`HANDCHECKS.md`](HANDCHECKS.md), [`LIMITS.md`](LIMITS.md), deterministic [`../../Makefile`](../../Makefile), removed `elapsed_seconds` from `verification.json` for byte-identical rebuilds, reformatted [`DEVIATIONS.md`](DEVIATIONS.md) as dated 1–2 line bullets, and updated [`PRIOR_AUDIT.md`](PRIOR_AUDIT.md) (`favors`, minimal `arXiv:2509.01829` v3 citation). |
