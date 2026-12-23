# Solved conjectures in econometrics and mechanism design

Mathematical proofs, exact-rational counterexamples, and sharp minimax bounds in econometric theory, causal inference, and mechanism design. Includes reproducible verification code and independent adversarial audits.

Curated by Aadhav Rajesh (with Gemini 4 Neon and independent Claude audits).

---

## Results

| # | Problem & Verdict | Artifacts | Verification |
| :---: | :--- | :--- | :---: |
| 1. | **[ECON-004 — Modern Staggered-DiD Worst-Case Bias (`CS-NT` vs. `BJS`) & Minimax-MSE Showdown](campaigns/econ_004_did_minimax/):** Universal conjecture $\mathrm{WorstCaseBias}(\text{CS-NT}) \le \mathrm{WorstCaseBias}(\text{BJS})$ under pre-trend-bounded smoothness set $\Delta(\varepsilon, M)$ is **DISPROVED** by exact-rational $C = 3$ witnesses at $M = 0$ and small $M > 0$ (relative margins $0.003\%$–$0.020\%$); **PROVED** for all estimators with non-positive pre-treatment weights and for all $C = 1$ panels (`CS-NT` $<$ `BJS`, though `Minimax-Bias` $<$ `CS-NT`); plus exact saddle-point `Minimax-MSE` 3-regime RMSE frontier (`CS-NT` $\to$ `CS-NYT` $\to$ `BJS`). | [PROOF](campaigns/econ_004_did_minimax/PROOF.md) · [REPORT](campaigns/econ_004_did_minimax/MORNING_REPORT.md) · [REVIEW](ROOT_REVIEW.md) · [JSON](campaigns/econ_004_did_minimax/verification.json) | 🟡 |

![Campaign ECON-004: Staggered-DiD Worst-Case Bias Mechanism & Certified Minimax-RMSE Frontier](campaigns/econ_004_did_minimax/fig_econ_004_showdown.png)
*Featured visual ([`campaigns/econ_004_did_minimax/fig_econ_004_showdown.png`](campaigns/econ_004_did_minimax/fig_econ_004_showdown.png)): Panel A shows the exact-rational (`fractions.Fraction`) positive early `BJS` pre-weights on Cohort 3 of Witness 1A driving the $C = 3$ disproof (with its economically tiny $-0.011\%$ margin); Panel B shows the certified 3-regime worst-case RMSE frontier across $\sigma \in [0.01, 0.50]$ with all 52 plotted points certified to $0 \le \text{gap} < 10^{-8}$ (max gap $1.9 \times 10^{-14}$).*

---

## Open problems & current research

- **Open Conjecture 1 ($C = 2$ Dominance of `CS-NT` over `BJS`):** For every balanced staggered-adoption panel with $C = 2$ treated cohorts ($2 \le g_1 < g_2 \le T - 1$), does $\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, 0) \le \mathrm{WorstCaseBias}(\text{BJS}; \varepsilon, 0)$ (and more generally for all $M \ge 0$) hold universally?
  - *Current status:* **Unproven.** Over 100,000 random $M = 0$ draws (and 30,000 random $M > 0$ draws at $T < 30$) found zero reversals, while the naive $p_0 \to 0$ heuristic $-W^{\text{BJS}}_{2,t} \le v_1$ fails on interior shares (e.g., $T = 6, g = (2, 4), p = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$ gives $-W^{\text{BJS}}_{2,2} = \frac{5}{24} > v_1 = \frac{1}{6}$).
- **Further open directions:** Structural characterization of `BJS < CS-NT` reversals for general $C > 3$, and minimax-MSE frontiers under serially correlated (AR(1) / clustered) error structures.
- Active discovery, experimentation, and unverified drafts live on the [`research`](../../tree/research) branch; `main` receives only audited promotions recorded in [`ROOT_REVIEW.md`](ROOT_REVIEW.md).

---

## Verification

Verification badges in the Results table follow the strict legend enforced by [`scripts/check_readme_verification.py`](scripts/check_readme_verification.py):

- `✅` — Full Lean 4 machine-checked formalization (no `sorry`s, kernel-verified) + `APPROVED_FOR_MAIN`.
- `🟢` — Partial Lean 4 formalization + computer-assisted certificate + `APPROVED_FOR_MAIN`.
- `🟡` — Exact-rational (`fractions.Fraction`) / certified LP & saddle-point computer-assisted proof + `APPROVED_FOR_MAIN` (no Lean formalization).
- `⬜` — Audited written proof + cross-check script (or in-progress work).
- `★` — Outside human confirmation (appended when independently confirmed by an external human referee).

### One-command byte-identical reproduction (clean clone)

```bash
make venv && make all
```

`make all` deterministically rebuilds the flagship figure, tradeoff ledger, and [`verification.json`](campaigns/econ_004_did_minimax/verification.json) under `python -O`, verifies all exact-rational certificates and `< 1e-8` one-sided saddle-point gaps, and runs `python3 scripts/check_readme_verification.py`.

---

## Layout

- [`campaigns/`](campaigns/) — Self-contained campaign directories (`SPEC.md`, `oracle.py`, `verify.py`, `verification.json`, `PROOF.md`, `MORNING_REPORT.md`, `PRIOR_AUDIT.md`, `DEVIATIONS.md`, `HANDCHECKS.md`, `LIMITS.md`, figure & search scripts).
- [`scripts/`](scripts/) — Repository-wide governance and verification checks ([`check_readme_verification.py`](scripts/check_readme_verification.py)).
- [`ROOT_REVIEW.md`](ROOT_REVIEW.md) — External referee audit gate (`PENDING_EXTERNAL_AUDIT` $\to$ `APPROVED_FOR_MAIN`) and immutable anchor checksums.
- [`AGENTS.md`](AGENTS.md) — Discovery, exact-rational certification, and `research` $\to$ `main` promotion governance.
- [`Makefile`](Makefile) & [`requirements.txt`](requirements.txt) — Pinned Python environment (`numpy==2.0.2`, `scipy==1.13.1`, `matplotlib==3.9.4`) and deterministic rebuild targets.

---

## Precise scope

All caveats are documented in full in [`campaigns/econ_004_did_minimax/LIMITS.md`](campaigns/econ_004_did_minimax/LIMITS.md) and [`ROOT_REVIEW.md`](ROOT_REVIEW.md):

- **Pre-trend-bounded smoothness set vs. pure Rambachan–Roth:** $\Delta(\varepsilon, M)$ combines symmetric pre-period bounds $|\delta_{c,t}| \le \varepsilon$ ($t < g_c$) with second-difference smoothness $|\Delta^2 \delta_{c,t}| \le M$, distinct from pure Rambachan–Roth $\Delta^{SD}(M)$ (which pins $\delta_{c, g_c - 1} = 0$ with no $\varepsilon$ bound).
- **Economically negligible $C = 3$ disproof margins:** Witnesses 1A/1B/2A/2B decisively refute the universal conjecture in exact `Fraction`, but their relative margins are tiny ($\approx 0.01\%$–$0.02\%$ at $M = 0$; $0.003\%$–$0.006\%$ at $M > 0$) and require long horizons ($T \in \{80, 200\}$), skewed cohort shares ($p_0 \in \{0.01\%, 1\%\}$, dominant cohort $73\%$–$78\%$), and tiny curvature ratios ($M/\varepsilon \le 10^{-3}$).
- **Reference-pinned ($\delta_{c, g_c - 1} = 0$) sensitivity:** Under pinning, Theorem 1 holds and $M = 0$ biases halve identically (1A & 2A survive), **but Witnesses 1B and 2B reverse sign at their stated $M$** (`BJS - CS-NT = +5.0e-5`, `+1.0e-2`), persisting at $M/2$ (and smaller $M$) via witness-specific $1/2$ rescaling rather than independent robustness. Fixed-estimator *bias orderings* on showcases and the frontier remain unchanged, while pinned RMSE shifts (Panel (b) `BJS/CS-NT` drops from `2.11x` to `1.74x`; frontier crossovers move from `0.067 / 0.174` to `0.073 / 0.127`).
- **Sampling-error & float-certification boundaries:** All variance and RMSE rankings assume balanced panels with no covariates and homoskedastic, serially uncorrelated (i.i.d.) errors across periods (which favors `BJS`'s variance advantage; positive serial correlation is not evaluated). Fixed estimators (`CS-NT`, `CS-NYT`, `BJS`, `Minimax-Bias`) are certified in exact `fractions.Fraction`; `Minimax-MSE` is float64 saddle-point certified (`0 <= gap <= 3.69e-14`), and the pinned sensitivity check in `verify.py` is float64 LP-only.

---

## Primary sources & how to cite

### Key econometric sources
- **Callaway, B. & Sant'Anna, P. H. C. (2021).** "Difference-in-Differences with Multiple Time Periods." *Journal of Econometrics*, 225(2): 200–230.
- **Borusyak, K., Jaravel, X. & Spiess, J. (2024).** "Revisiting Event-Study Designs: Robust and Efficient Estimation." *Review of Economic Studies*, 91(6): 3253–3285.
- **Rambachan, A. & Roth, J. (2023).** "A More Credible Approach to Parallel Trends." *Review of Economic Studies*, 90(5): 2555–2591.
- **Armstrong, T. B. & Kolesár, M. (2018; 2021).** "Optimal Inference in a Class of Regression Models," *Econometrica*, 86(2): 655–683; "Finite-Sample Optimal Estimation and Inference on Average Treatment Effects Under Unconfoundedness," *Econometrica*, 89(3): 1141–1177 / "Sensitivity Analysis Using Approximate Moment Condition Models," *Quantitative Economics*, 12(1): 77–108.
- **Roth, J., Sant'Anna, P. H. C., Bilinski, A. & Poe, J. (2023).** "What's Trending in Difference-in-Differences? A Synthesis of the Recent Econometrics Literature." *Journal of Econometrics*, 235(2): 2218–2244 (§3.3).
- **Marcus, M. & Sant'Anna, P. H. C. (2021).** "The Role of Parallel Trends in Event Study Settings: An Application to Environmental Economics." *Journal of the Association of Environmental and Resource Economists*, 8(2): 235–275.

### How to cite

```bibtex
@misc{rajesh2026econ_conjectures,
  author       = {Rajesh, Aadhav},
  title        = {Solved Conjectures in Econometrics and Mechanism Design},
  year         = {2026},
  howpublished = {\url{https://github.com/aadhavr/econ-conjectures}},
  note         = {Exact-rational proofs, counterexamples, and minimax bounds with reproducible verification code}
}
```
