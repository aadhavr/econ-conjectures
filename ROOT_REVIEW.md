# ROOT_REVIEW.md — External Referee Gate

**Audit Status:** `PENDING_EXTERNAL_AUDIT`
**Referee verdict (ECON-004):** **REVISE** — do not merge to `main`. (As a journal submission: reject.)
**Target:** `research` -> `main`, commit `5dbb5ab`
**Referee:** Claude Sonnet 5.6 (Claude Code), 2026-12-23. Not the designated Claude Pro referee; a same-vendor model is weak independence.

---

## What survives

| Item | Result |
| :--- | :--- |
| Rerun of `verify.py` (scratch copy) | PASS; `verification.json` identical except `elapsed_seconds` |
| SHA-256 of `SPEC.md`, `oracle.py`, figure | Match |
| `CS-NT`, `CS-NYT`, `BJS` weights | Correct for the observation-weighted ATT (CS `simple`, base `g-1`; NYT = `G>t` incl. never-treated; BJS = imputation on Ω₀) |
| Lemma 1, Proposition 1 | Correct |
| Theorem 1 inequality | Correct. `s*` bound, ramp, kink (`0 ≤ Δ² ≤ M`), `r*=1`, `r*=g-1`, `M=0`, `ε=0`, ties all check; 3,000 random tests, 0 violations |
| Witnesses 1A/1B/2A/2B | Valid. No float leakage: floats only pick a basis; feasibility and `primal == dual` are pure `Fraction`. M=0 values reproduced by separate code |
| Theorem 3 identity and saddle argument | Correct (state the weak-duality line and define `Q`) |

## Major objections (block promotion)

1. **"C=1 Optimality of CS-NT" is false** (PROOF §2 heading). `Minimax-Bias` is strictly better at C=1 (T=3, ε=1, M=1/10: 0.1 vs 2.1). Theorem 1 covers only non-positive pre-weights.
2. **"Positive weights on *later* cohorts are necessary" is false** (MORNING_REPORT §1.A.1). Theorem 1 only requires a positive pre-weight on *some* treated cohort.
3. **The C=2 bound is not a proof** (PROOF §3).
   - "Cohort 2 absorbs `-v_1`" holds only as `p_0 → 0`; no argument that this limit is extremal.
   - Counterexample to the premise: T=6, g=(2,4), p=(1/3,1/3,1/3): `-W_{2,2} = 5/24 > v_1 = 1/6`.
   - The conclusion may be true (100k random M=0 draws: no reversal), but it is unproven.
   - C=2 with M>0 is not addressed (30k random draws, T<30: none found).
4. **Verdict overclaims.** `DISPROVED_FOR_STAGGERED_C_GE_3` reads as universal. Shown: particular C=3 panels. Extension to C>3 is not argued.
5. **Panel (c) optimality certificate fails its own `<1e-8` threshold.**
   - Exact-`Fraction` `W*(δ)` and feasible `δ`: saddle gap **≥ 1.51e-8** (bracket up to 1.83e-8). Panel (b) passes (1.3e-9 to 3.0e-9).
   - The `-1.1e-9` gap is **not** IEEE roundoff: `worst_case_bias_lp` uses HiGHS default tolerances and under-reports bias by about 9e-9.
   - `verify.py` tests `abs(gap)`, hiding the sign. Fix tolerances, test one-sided, certify with bounds.
   - RMSE values are unaffected at reported precision; the certification claim is not.
6. **Frontier uses uncertified optima.** Gaps 2.0e-6 (σ=.01), 1.8e-7 (σ=.02), 3.4e-8 (σ=.05) all exceed 1e-8, yet support "saves up to 38.4%". Also "within 0.5%–6%" vs 6.26% at σ=.18.
7. **The counterexamples are economically null.**
   - Relative margins about 1.1e-4 (1A) and 2.0e-4 (2A).
   - Never-treated share `p_0` = 0.01% (1A) and 1% (2A); one cohort holds 73–78%.
   - `M/ε ≤ 1e-3`; T = 80 or 200.
8. **Unreproducible claims.**
   - T=300 and T=400 witnesses with `min p ≥ 0.05`: no script, full `p`, or certificate.
   - "Monotonic decay crossing zero": no artifact.
   - "Require T≥50" and "`CS-NT` almost always lower for T≤25": heuristic search only, not a result. (My non-exhaustive search: C=4–6 cross at T=60; C=3 crossed at T=80, not by T=70.)
9. **Specification drift from Rambachan–Roth.**
   - `|δ_pre| ≤ ε` plus `Δ^SD(M)` is a custom set, not RR's `Δ^SD`, which normalizes the reference period and has no ε.
   - Since bias is shift-invariant, the constraint is effectively pre-period range `≤ 2ε`, so slopes shrink like `2ε/(g-1)`. The mechanism depends on this.
   - Pinning `δ_{g-1}=0` halves every M=0 bias (M=0 ranking survives); M>0 is untested.
   - Drop the "Symmetric Rambachan-Roth" label or justify it, and report a sensitivity.
10. **Panel (c) "visually flat" is misleading.**
    - Pre-period `|δ| ≤ 0.05`, but post-period `δ` reaches -3.59 (72×ε); cohort 1 has only two pre-periods.
    - The curvature floor alone is 0.73 of an ATT of 1.
    - `Minimax-MSE` "preserves the sign" in expectation only, with SD ≈ 0.54.

## Minor objections

- PROOF §5 says all biases, variances and sign-flips are exact-rational; `Minimax-MSE` ones are float.
- Theorem 2 mechanism ("cumulative gain grows with T", "annihilating") is narrative, not proof.
- BJS uniform pre-weights at C=1 (strictness step) are asserted; add the one-line derivation.
- `exact_rational_verified` and `overall_status` are hard-coded; `verify.py` relies on `assert` (disabled by `python -O`).
- The certifier is incomplete: it raised on a degenerate vertex (`primal ≠ dual`). Sound, but not general.
- RMSE rankings assume errors iid across periods, which favors `BJS`; no serial-correlation check.
- Showcases are search-selected; "applied-realistic" rests only on `min p ≥ 0.05`.
- "Folk wisdom" conjecture has no citation.
- PRIOR_AUDIT: Roth & Sant'Anna (2023) is about efficiency under randomized rollout timing, not linear-trend minimax weighting.
- "Immutable, locked before search" is unverifiable: spec, oracle and results share one commit. No `PLAN.md`, `DEVIATIONS.md`, `HANDCHECKS.md`, `LIMITS.md` or `Makefile`.

## Prior art

| Source | Finding | Depth checked |
| :--- | :--- | :--- |
| Roth, Sant'Anna, Bilinski & Poe (2023), §3.3 | BJS can be more biased than CS when PT holds only approximately; verbal example, no dominance theorem | HTML, via fetch agent |
| Rambachan & Roth (2023) | Know of no cross-estimator comparison | From memory only |
| BJS (2024) | Efficiency result; know of no worst-case bias comparison | Not re-read |
| Marcus & Sant'Anna (2021) | Robustness/efficiency trade-off across PT assumptions | Search summary |
| arXiv 2509.01829 | Maps CS-NYT and imputation biases to common "block biases"; closely related, uncited | Search summary |

- Neither Theorem 1 nor the Theorem 2 witnesses found as stated. Not finding them does not establish novelty.
- Theorem 1 is a short argument (Hölder plus one worst-case path); frame it as a lemma.
- Required: cite the above and read BJS, RR and 2509.01829 in full before any novelty claim.

## Required for approval

- Fix objections 1, 2, 4 wording in PROOF, MORNING_REPORT, README, `verification.json`.
- Prove the C=2, M=0 claim or label it a conjecture.
- Fix LP tolerances and the gap test; recertify panel (c) and the frontier. `oracle.py` is immutable, so log the amendment per `AGENTS.md` §2.
- Delete or reproduce the claims in objection 8.
- Disclose margins and shares (7) and the Δ definition (9); reword panel (c).

---

## Campaigns

| Campaign | Slug | Branch | Internal Verification | External Audit |
| :--- | :--- | :--- | :--- | :--- |
| ECON-004 | `econ_004_did_minimax` | `research` | `PASS` | `REVISE` |

## Immutable Anchor Checksums (ECON-004)

### Commit `5dbb5ab` (Pre-Revision)
- `campaigns/econ_004_did_minimax/SPEC.md`: `af317bf431a31e26c1a96a87c9543f1bb25b21826a03480df2506cc6899a543c`
- `campaigns/econ_004_did_minimax/oracle.py`: `40705edb98a2db9275e9353c63bf3a19ee63bf7566c8a9ca8efcdc4fd828ea7d`
- `campaigns/econ_004_did_minimax/fig_econ_004_showdown.png`: `3940417af8d257e29d3dadda11b1df1fd7d314805832a4efd857b3f1e0ee971c`

### Post-Audit Revision v1.1 (Awaiting External Re-Audit; Amendments Logged in `DEVIATIONS.md`)
- `campaigns/econ_004_did_minimax/SPEC.md`: `da5a398742856dab4f0601dc66cf347590db9504f85fab72c10d691ae2e3df73`
- `campaigns/econ_004_did_minimax/oracle.py`: `6a22276824251e8c31fdc46c7414423fa4b2141c39dd4fc31db6fcc8c1c1154d`
- `campaigns/econ_004_did_minimax/fig_econ_004_showdown.png`: `68e850c08f86b108d062fe6c0fcfca208a6009594df41d5a240267123f76af49`

**Author Revision Summary (2026-12-23):** All 10 major objections and all minor objections above have been addressed on `research` (`Audit Status` remains `PENDING_EXTERNAL_AUDIT` pending independent re-audit; `main` remains untouched). Full amendment log in `campaigns/econ_004_did_minimax/DEVIATIONS.md` and point-by-point summary in `campaigns/econ_004_did_minimax/MORNING_REPORT.md`.
