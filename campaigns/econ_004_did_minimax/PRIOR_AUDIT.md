# Campaign ECON-004: Prior-Art & Literature Audit (`PRIOR_AUDIT.md`)

**Campaign:** `econ_004_did_minimax` — Modern Staggered-DiD Worst-Case Bias & Minimax-MSE Showdown

---

## 1. Exact Alignment with Cited Econometric Literature

We verified the exact alignment — and explicitly noted every deliberate modeling boundary — between [`SPEC.md`](SPEC.md), [`oracle.py`](oracle.py), and the staggered-adoption DiD and sensitivity-analysis literature:

1. **Callaway & Sant'Anna (2021, *Journal of Econometrics*), "Difference-in-Differences with Multiple Time Periods":**
   - `CS-NT` implements the unconditional never-treated group-time estimator $\widehat{\mathrm{ATT}}(g, t) = (\bar{Y}_{g,t} - \bar{Y}_{g,g-1}) - (\bar{Y}_{\infty,t} - \bar{Y}_{\infty,g-1})$ (eq. 2.4) aggregated via the `simple` overall ATT weights $v_{g,t} \propto P(G=g)$ for $t \ge g$ (Section 3.1).
   - `CS-NYT` implements the unconditional not-yet-treated estimator (eq. 2.5) comparing cohort $g$ at $(g-1, t)$ against all units with $G > t$ (including the never-treated cohort $0$), aggregated with the exact same overall ATT weights $v_{g,t}$.
   - **Sun & Abraham (2021, *Journal of Econometrics*) equivalence:** On a balanced panel with a never-treated cohort and no covariates, omitting relative period $e = -1$ in the saturated interaction-weighted regression yields cell-level estimates identically equal to `CS-NT`.

2. **Borusyak, Jaravel & Spiess (2024, *Review of Economic Studies*), "Revisiting Event-Study Designs: Robust and Efficient Estimation":**
   - `BJS` implements the exact cohort-size-weighted two-way fixed effects imputation estimator on untreated cells $\Omega_0$, targeting the exact same observation-weighted overall post-treatment ATT $v_{c,t} = p_c / S_1$.
   - **Efficiency / BLUE cross-check & i.i.d. error assumption:** `verify.py` verifies directly that our exact-rational `BJS` weights match the unique global minimizer of $\mathrm{Var}(W)$ (`Minimax-MSE` at $\varepsilon = M = 0$) to `0.0` numerical error under homoskedastic, serially uncorrelated (i.i.d.) errors across periods. Importantly, this i.i.d. error assumption favors `BJS`'s variance advantage over `CS-NT`; under positive serial correlation across periods (e.g., AR(1) errors), `BJS`'s variance advantage shrinks and our i.i.d. RMSE rankings do not automatically carry over without replacing $\mathrm{Var}(W)$ by the clustered/serially-correlated quadratic form $W^\top \Sigma W$.

3. **Marcus & Sant'Anna (2021, *Journal of the Association of Environmental and Resource Economists*, 8(2): 235–275), "The Role of Parallel Trends in Event Study Settings: An Application to Environmental Economics", and Roth, Sant'Anna, Bilinski & Poe (2023, *Journal of Econometrics*, §3.3), "What's Trending in Difference-in-Differences? A Synthesis of the Recent Econometrics Literature":**
   - Marcus & Sant'Anna (2021) formalize the core robustness-vs.-efficiency trade-off across stronger vs. weaker parallel-trends assumptions in staggered event studies.
   - Roth, Sant'Anna, Bilinski & Poe (2023, §3.3) specifically discuss how imputation estimators (`BJS`), by averaging over all pre-treatment periods, achieve lower variance under homoskedastic i.i.d. errors but can incur larger bias than `CS` estimators (which difference only against $t = g - 1$) when parallel trends hold only approximately across pre-periods. Our primary conjecture formalizes and tests whether this verbal robustness intuition holds *universally* in worst-case bias under $\Delta(\varepsilon, M)$.

4. **Rambachan & Roth (2023, *Review of Economic Studies*), "A More Credible Approach to Parallel Trends":**
   - **Explicit specification distinction:** Pure Rambachan & Roth (2023) $\Delta^{SD}(M)$ normalizes the reference period $\delta_{c, g_c - 1} = 0$ and imposes no deterministic pre-period bound $\varepsilon$ (instead performing inference conditional on noisy pre-treatment event-study estimates). Our set $\Delta(\varepsilon, M)$ is a distinct deterministic **pre-trend-bounded smoothness set** combining $|\delta_{c,t}| \le \varepsilon$ ($t < g_c$) with $|\Delta^2 \delta_{c,t}| \le M$.
   - Because admissible estimators are shift-invariant per cohort, $|\delta_{\text{pre}}| \le \varepsilon$ bounds the pre-period range by $2\varepsilon$ (so linear slopes shrink like $2\varepsilon/(g_c - 1)$). To verify sensitivity to this modeling choice, [`verify.py`](verify.py) and [`PROOF.md`](PROOF.md) §3 evaluate the reference-pinned set $\Delta_{\text{pin}}(\varepsilon, M)$ ($\delta_{c, g_c - 1} = 0$, float64 LP check): Theorem 1 still holds and $M = 0$ biases halve identically (preserving Witnesses 1A and 2A), **but Witnesses 1B and 2B reverse sign at their stated $M$** (`BJS - CS-NT = +5.0e-5` and `+1.0e-2`), persisting at $M/2$ (and smaller $M$) via witness-specific $1/2$ rescaling of the symmetric differences (not independent robustness). Moreover, while fixed-estimator **bias orderings** on Showcases (a)–(c) and the Frontier panel remain unchanged under pinning (biases $14.0\%$–$36.1\%$ smaller; $5.6\%$–$7.7\%$ smaller on Witness 3), RMSE metrics shift: pinned Panel (b) `BJS/CS-NT` RMSE drops from `2.11x` to **`1.74x`** (below `SPEC.md`'s unpinned `2x` bar) and frontier crossovers shift from `0.067 / 0.174` to **`0.073 / 0.127`**.
   - **Pre-period compactness condition ($g_c \ge 2$ in 0-indexed time):** Bounding post-treatment extrapolation via $\Delta^{SD}(M)$ requires at least two pre-treatment periods per treated cohort ($g_c \ge 2$ under 0-indexed $t \in \{0, \dots, T-1\}$, equivalent to $g_c \ge 3$ under 1-indexed time).

5. **Liu (2025, `arXiv:2509.01829` v3), "Cohort-Anchored HonestDiD":**
   - Closely related recent work introducing cohort-anchored sensitivity analysis for staggered event studies via cohort-specific "block biases" and a linear bias decomposition (`CohortHonestDiD`). (Note: the v3 abstract focuses on cohort-anchored sensitivity analysis for staggered event studies and does not mention imputation estimators; we have not read the full v3 manuscript.) Whereas Liu (2025) focuses on cohort-anchored robust inference, our campaign focuses on worst-case bias comparisons (`CS-NT` vs. `BJS` vs. `CS-NYT`) and exact saddle-point `Minimax-MSE` linear weighting over $\mathcal{W}(\mathcal{P})$.

6. **Armstrong & Kolesár (2018, *Econometrica*; 2021, *Journal of Econometrics*), Donoho (1994, *Annals of Statistics*), Roth & Sant'Anna (2023, *Journal of Political Economy Microeconomics*, 1(4): 669–709), and Arkhangelsky et al. (2021, *AER*):**
   - Our `Minimax-MSE` solver and Theorem 3 saddle-point lower-bound certificate specialize the Armstrong-Kolesár / Donoho hardest-1D-subproblem minimax linear estimation framework to the staggered-DiD affine subspace $\mathcal{W}(\mathcal{P})$ and polytope $\Delta(\varepsilon, M)$.
   - **Correction to prior draft:** Roth & Sant'Anna (2023, *JPE Microeconomics*, "Efficient Estimation for Staggered Rollout Designs") studies **efficiency under randomized / quasi-random staggered rollout timing**, *not* linear-trend minimax weighting. We cite it strictly for its staggered-rollout efficiency context, alongside Arkhangelsky et al. (2021, *AER*, SDID) for synthetic time-weighted DiD.

7. **Roth (2022, *AER: Insights*), "Pretest with Caution: Event-Study Estimates after Testing for Parallel Trends":**
   - Roth (2022) shows that pre-trend tests have low power against smooth violations and induce pre-testing distortions. Showcase Panel (c) illustrates deterministically how a pre-trend bounded by $|\delta_{\text{pre}}| \le 0.05$ can still compound via $|\Delta^2 \delta| \le 0.03$ to large post-period drift ($-3.59$ over 12 post-periods) and flip the expected sign of standard estimators — while transparently noting that reducing that bias via `Minimax-MSE` entails substantial sampling variance ($\mathrm{SD} \approx 0.54$).

---

## 2. Modest Novelty & Audit-Trail Assessment

1. **Bounded Novelty Statement:**
   - Neither Theorem 1 (non-positive pre-weight dominance of `CS-NT` and $C = 1$ dominance over `BJS`) nor the exact-rational $C = 3$ witnesses showing $\mathrm{WorstCaseBias}(\text{BJS}) < \mathrm{WorstCaseBias}(\text{CS-NT})$ were located in the cited literature during this audit. However, not locating a result in our literature check does not guarantee absence in the full literature (particularly across working papers and full texts of BJS 2024, Rambachan & Roth 2023, and Liu 2025 `arXiv:2509.01829`).
   - Structurally, Theorem 1 is a concise extremal-path lemma (Hölder + one convex ramp), and Witnesses 1A/1B/2A/2B have tiny economic margins ($0.003\%$–$0.020\%$); their value is resolving the exact mathematical boundary of the universal worst-case bias comparison cleanly in `fractions.Fraction`.
2. **Transparent Commit & Amendment History (`DEVIATIONS.md`):**
   - In the initial `research` commit (`5dbb5ab`), `SPEC.md`, `oracle.py`, and results were committed together, so pre-search locking cannot be independently proven from git history alone.
   - All post-audit revisions to `SPEC.md` (terminology clarification, i.i.d. note, figure specification) and `oracle.py` (tighter `1e-10` HiGHS tolerances, degenerate-vertex exact simplex fallback, exact-master Simplicial Decomposition, and strict one-sided `0 <= mse_upper - mse_lower < 1e-8` certification) are explicitly documented with before/after SHA-256 checksums in [`DEVIATIONS.md`](DEVIATIONS.md). No mathematical constraint or pass/fail criterion was weakened.
