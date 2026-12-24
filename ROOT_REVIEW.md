# ROOT_REVIEW.md — External Referee Gate

**Audit Status:** `APPROVED_FOR_MAIN`
**Referee verdict (ECON-004):** **PASS** (Lean 4 audit of `6f6c8e0`, 2026-12-23): no blockers. Partial formalization (🟢).
**Target:** `research` -> `main`, commit `6f6c8e0` plus this review commit
**Referee:** Claude Sonnet 5.6 (Claude Code), 2026-12-23. Not the designated Claude Pro referee; a same-vendor model is weak independence.

---

## Lean 4 audit of `6f6c8e0` (2026-12-23): PASS

| Check | Result |
| :--- | :--- |
| `scripts/verify_lean.sh`, repo and fresh clone | Exit 0; 22 theorems; only `propext`, `Classical.choice`, `Quot.sound` (clone reused downloaded Mathlib packages) |
| `leanchecker` on `Defs`, `Theorems`, `Counterexamples` | Exit 0 |
| Kernel bypasses (`set_option`, custom `macro`/`elab`/`notation`, `opaque`, `extern`) | None found by grep |
| `make all`, repo and fresh clone (existing `.venv`) | Exit 0; `git status` clean |
| `Panel`, `Admissible`, `variance`, `InDelta` vs `SPEC.md` §§1–3, 5 | Match (`p` real, a generalization) |
| `weightsCSNT`, `weightsCSNYT` vs §4 | Match |
| `worstCaseBias` (`sSup`) | Not vacuous: `bias_bddAbove` holds for every `W`; set nonempty for `ε, M ≥ 0` |
| `IsBJS` vs §4 | Normal equations; proved to be the unique variance minimizer, `SPEC.md`'s equivalent definition |
| `witness1_isBJS` | Proves `IsBJS` for `witness1BJS`. Literals equal a separate exact `Fraction` solve of the §4 weighted OLS and `oracle.weights_bjs_exact` |
| Witness 1A/1B biases | All four values reproduced by the same separate code; match `verification.json` |

### Not covered by Lean (not blockers)
- Witnesses 2A/2B, `Minimax-MSE` and the frontier, pinned sensitivity: Python only.
- Uniqueness of `Minimax-Bias` (Proposition 1) is not formalized.
- OLS argmin ⇔ `IsBJS` is not formalized; existence of `IsBJS` weights is proved only for `C = 1` and Witness 1.
- Witness 3 is `CS-NYT < CS-NT`; it does not bear on `BJS`.
- `verify_lean.sh` scan would miss `set_option debug.skipKernelTC`; `make all` does not run Lean.

---

## Re-audit of `eef7ee2` (2026-12-23): PASS

Same referee as below: it wrote the original review and a reverted fix, so it is not the independent referee `AGENTS.md` §1 describes. The repository owner accepted this review as sufficient for approval.

| Check | Result |
| :--- | :--- |
| Fresh clone: `make venv && make all` | Exit 0; `git status` clean |
| `SPEC.md`, `oracle.py`, figure hashes | Unchanged from v1.2 |
| B1–B5 | Still resolved |
| B6 (`HANDCHECKS.md` §5) | Resolved. Witness pinned paths are monotone in [−1, 0]; BJS<CS-NT at 41 grid values of M in [0, M/2] |
| B7 (pinned ranges) | Resolved: 14.0%–36.1% and 5.6%–7.7% match |
| Pinned 1B/2B signs (repo check is float-only) | Confirmed by referee in exact `Fraction` at M and M/2 |

### Carried caveats (not blockers)
- Margins of the C=3 witnesses are economically negligible; C=2 is open.
- M>0 disproof depends on the unpinned set; it reverses under pinning at the stated M.
- Minimax-MSE is float-certified; pinned sensitivity is float-only in the repo.
- No pre-registration before `5dbb5ab`; BJS, RR and arXiv:2509.01829 not read in full.

---

## Re-audit of `ed0b789` (2026-12-23)

Same referee and independence caveat as below.

| Item | Status | Evidence (fresh clone) |
| :--- | :--- | :--- |
| B1 pinned disclosure | Resolved | README, MORNING_REPORT, PRIOR_AUDIT, PROOF, LIMITS state the 1B/2B reversal and RMSE shifts |
| B2 universal BJS claim | Resolved | "can generate" + counterexample checked in `verify.py` |
| B3 decomposition check | Resolved | `verify_witness_cohort_decompositions`, exact `Fraction` |
| B4 point count | Resolved | Figure says 52; `verify.py` certifies all 52 |
| B5 files and rebuild | Resolved | `make all PYTHON=<existing venv>` exits 0; `git status` clean afterwards |

`SPEC.md` and `oracle.py` unchanged; figure hash matches; `main` at `9feae1a`.

### Remaining blockers
- **B6. False general identity** (`HANDCHECKS.md` §5).
  - "For any" pinned δ, `2δ−κ` has pre-period range ≤ 2ε: false. δ_pre=(−1, 1, 0), ε=1 gives (−2, 2, 0).
  - `pin(ε, M/2) = ½·sym(ε, M)` fails in 339 of 4,344 random cases (e.g., T=10, g=(2,8), p=(5/22, 9/22, 4/11), M=2, CS-NYT: 17.2203 vs 16.9056).
  - It does hold on the witnesses (numerically) and at M=0. Fix: restrict §5 to those.
- **B7. Wrong range** (`PROOF.md` §3, item 3): pinned biases are not "15%–36% smaller". Actual: 14.0%–36.1% on showcases and frontier, 5.6%–7.7% on Witness 3. Present since `7da87e7`; I missed it.

### Non-blocking
- `make all` needs a `.venv` that a fresh clone lacks, and no file pins numpy, scipy or matplotlib.
- Pinned sensitivity is float-only; bias orderings and pinned RMSE values are recorded, not asserted. Say so in `LIMITS.md`.
- "Persist only at M/2" (README and others): say "persist at M/2"; smaller M is not excluded.
- `DEVIATIONS.md` bullets still exceed 1–2 lines.

---

## Re-audit of `7da87e7` (2026-12-23)

Referee: Claude Sonnet 5.6, same session as the original review. That session also wrote a fix that was reverted before `7da87e7`, so independence is weak.

### Checks run
| Check | Result |
| :--- | :--- |
| `python -O verify.py`, fresh clone | PASS; checker PASS |
| Rebuild figure + tradeoffs | Byte-identical; `verification.json` differs only in `elapsed_seconds` |
| `SPEC.md`, `oracle.py`, figure hashes | Match the v1.1 list |
| Saddle gaps (3 panels, 9 frontier nodes), independent exact-`Fraction` bounds | All ≤ 3.5e-14 |
| Original review text | Unaltered (author added checksums and a summary) |
| `main` | Untouched (`9feae1a`) |

### Blockers

- **B1. Adverse sensitivity result omitted or misstated** (M9).
  - `MORNING_REPORT`, `PRIOR_AUDIT` say the M>0 reversals "persist at half curvature" but omit that **1B and 2B reverse at their stated M** when `δ_{g-1}=0` (BJS−CS-NT = +5.0e-5, +1.0e-2). `README` is silent. `PROOF` §3 discloses it.
  - The half-curvature cases are exactly half the symmetric differences, so they are a rescaling, not extra robustness.
  - "All Showcase/Frontier orderings unchanged" was checked for bias only. Pinned RMSE: panel (b) `BJS/CS-NT` is **1.74×, not 2.11×** (below the SPEC's 2× bar), and the frontier crossovers move from 0.067/0.174 to about 0.073/0.128.
  - Fix: state the reversal in README and MORNING_REPORT; restrict "unchanged" to bias orderings.
- **B2. False universal claim** (`PROOF` §2, `MORNING_REPORT` §1.A.2): `BJS` "naturally generates strictly positive" early pre-weights on later cohorts.
  - Counterexample: T=6, g=(2,4), p=(.49, .01, .50): cohort 2 pre-weights are -100/429, -100/429, -425/1716, -425/1716.
  - Fix: "can generate". (Missed in my first review.)
- **B3. Claimed verification does not exist** (`PROOF` §3): the cohort-by-cohort decomposition is said to be "verified in `verify.py`"; it is not computed there. The numbers are correct (rechecked). Add the check or drop the claim.
- **B4. Wrong count in the public figure:** "All 50 frontier points certified"; 52 are plotted. `verify.py` certifies only the 9 nodes; the rest are checked in `make_figure.py`. Fix the text (also `MORNING_REPORT`, "9/50").
- **B5. Minor objection m10 not addressed**, although the author note says all were:
  - No `HANDCHECKS.md`, `LIMITS.md` or `Makefile`.
  - `elapsed_seconds` breaks the byte-for-byte rebuild required by the research protocol.

### Status of original objections

| Objection | Status |
| :--- | :--- |
| M1 C=1 optimality; M2 "later cohorts"; M3 C=2; M4 verdict | Resolved |
| M5 gap / `abs`; M6 frontier | Resolved (independently rechecked) |
| M7 margins | Resolved |
| M8 unreproducible claims | Old claims removed; new one in B3 |
| M9 Δ definition | Renamed and tested; disclosure open (B1) |
| M10 panel (c) | Resolved |
| m1-m4, m6-m9, m11 | Resolved |
| m5 certifier | Fallback added; not stress-tested by me |
| m10 files | Open (B5); no retroactive `PLAN.md` is correct |
| Prior art | Cited; novelty claim bounded. BJS, RR still unread |

### Non-blocking
- `PRIOR_AUDIT`: i.i.d. errors "maximizes" BJS's variance advantage is unproven; say "favors".
- `PRIOR_AUDIT`: arXiv:2509.01829 is now v3 (26 Oct 2026), "Cohort-Anchored HonestDiD"; its abstract does not mention imputation. Check v3 before describing it.
- `DEVIATIONS.md`: protocol asks for 1–2 line dated bullets.
- Figure: add that the M>0 witnesses depend on the unpinned definition.

---

# Original review (of `5dbb5ab`)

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
| ECON-004 | `econ_004_did_minimax` | `research` | `PASS` | `PASS` (Lean audit of `6f6c8e0`) |

## Immutable Anchor Checksums (ECON-004)

### Commit `5dbb5ab` (Pre-Revision)
- `campaigns/econ_004_did_minimax/SPEC.md`: `af317bf431a31e26c1a96a87c9543f1bb25b21826a03480df2506cc6899a543c`
- `campaigns/econ_004_did_minimax/oracle.py`: `40705edb98a2db9275e9353c63bf3a19ee63bf7566c8a9ca8efcdc4fd828ea7d`
- `campaigns/econ_004_did_minimax/fig_econ_004_showdown.png`: `3940417af8d257e29d3dadda11b1df1fd7d314805832a4efd857b3f1e0ee971c`

### Post-Audit Revision v1.1 (Awaiting External Re-Audit; Amendments Logged in `DEVIATIONS.md`)
- `campaigns/econ_004_did_minimax/SPEC.md`: `da5a398742856dab4f0601dc66cf347590db9504f85fab72c10d691ae2e3df73`
- `campaigns/econ_004_did_minimax/oracle.py`: `6a22276824251e8c31fdc46c7414423fa4b2141c39dd4fc31db6fcc8c1c1154d`
- `campaigns/econ_004_did_minimax/fig_econ_004_showdown.png`: `68e850c08f86b108d062fe6c0fcfca208a6009594df41d5a240267123f76af49`

### Post-Audit Revision v1.2 (Addressing Re-Audit Blockers B1–B5; Awaiting External Re-Audit)
- `campaigns/econ_004_did_minimax/SPEC.md`: `da5a398742856dab4f0601dc66cf347590db9504f85fab72c10d691ae2e3df73` *(unchanged from v1.1)*
- `campaigns/econ_004_did_minimax/oracle.py`: `6a22276824251e8c31fdc46c7414423fa4b2141c39dd4fc31db6fcc8c1c1154d` *(unchanged from v1.1)*
- `campaigns/econ_004_did_minimax/fig_econ_004_showdown.png`: `b87819915972b9404bca02453a056cdfa3e247ee81b3fe3cede3e6937488e384` *(exact 52-point label + unpinned $M>0$ caption note)*

**Author Revision Summary (v1.2, 2026-12-23):** Resolved all 5 blockers (B1–B5) and all 4 non-blocking polish items from the `7da87e7` re-audit on `research` (`Audit Status` remains `PENDING_EXTERNAL_AUDIT`; `main` remains untouched at `9feae1a`). Added `HANDCHECKS.md`, `LIMITS.md`, and deterministic `Makefile`; removed `elapsed_seconds` from `verification.json` for byte-for-byte identical rebuilds (`make all` + double `python -O verify.py`).

**Author Revision Summary (v1.3, 2026-12-23):** Resolved remaining blockers B6–B7 and all 4 non-blocking polish items from the `ed0b789` re-audit on `research` (`SPEC.md`, `oracle.py`, and `fig_econ_004_showdown.png` unchanged; `Audit Status` remains `PENDING_EXTERNAL_AUDIT`; `main` remains untouched at `9feae1a`). Restricted `HANDCHECKS.md` §5 halving claim to $M=0$ and witness-specific 1B/2B behavior; corrected `PROOF.md` §3 pinned reduction ranges to `14.0%–36.1%` (showcases & frontier) and `5.6%–7.7%` (Witness 3); added pinned `requirements.txt` + `make venv`, asserted pinned bias orderings & RMSE checks in `verify.py` while noting float64-only pinned sensitivity in `LIMITS.md`, replaced `"persist only at M/2"` with `"persist at M/2"`, and tightened `DEVIATIONS.md` bullets to 1–2 lines.
