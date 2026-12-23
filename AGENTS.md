# AGENTS.md — Econometrics Conjectures Discovery Governance

This repository follows a strict, oracle-first mathematical discovery workflow modeled after Cinna Davis's `1337isnot1337/solved-conjectures` methodology, adapted for theoretical and computational econometrics.

## 1. Branch & Promotion Policy (`research` -> `main`)

1. **All discovery, experimentation, coding, proving, and auditing MUST happen on the `research` branch** (or a feature branch off `research`).
2. **`main` MUST remain clean** and receive changes **only** via audited promotion after an independent external referee (e.g., Claude Pro) reviews `ROOT_REVIEW.md` and updates its status from `PENDING_EXTERNAL_AUDIT` to `APPROVED_FOR_MAIN`.
3. Never commit unverified conjectures, floating-point-only witnesses, or failing verification states to `main`.
4. Every campaign promoted to `main` must pass:
   - `python3 campaigns/<slug>/verify.py` (producing an up-to-date `verification.json` with `"overall_status": "PASS"`), and
   - `python3 scripts/check_readme_verification.py` (exit code 0).

## 2. Immutable Specification & Oracle Rule

1. Every campaign lives in `campaigns/<campaign_slug>/` and MUST define two **immutable anchor files** before substantive search begins:
   - `SPEC.md`: Exact mathematical definitions, parameter spaces, estimands, constraint sets, and pass/fail criteria.
   - `oracle.py`: Deterministic verification oracle implementing independent checks of all structural properties (e.g., FE-invariance, exact heterogeneous-ATT unbiasedness to `< 1e-11`, feasibility in constraint polytopes, and exact-rational verification).
2. **Do not weaken `SPEC.md` or `oracle.py` to make a candidate result pass.** If a genuine specification defect is discovered during research, document the amendment explicitly in `PRIOR_AUDIT.md`, `PROOF.md`, and `ROOT_REVIEW.md` with its exact mathematical justification.
3. Record SHA-256 hashes of `SPEC.md` and `oracle.py` inside `verification.json` so external referees can verify immutability.

## 3. Exact-Rational Certification Standard (No Floating-Point Illusions)

1. Floating-point LP/QP solvers (e.g., SciPy HiGHS, SLSQP, interior-point) may be used for **discovery and search**, but **never** as the sole proof of a discrete mathematical claim, inequality, counterexample, or dual optimality certificate.
2. Every claimed counterexample, witness, primal/dual LP certificate, or sharp dominance inequality MUST be independently verified in **exact rational arithmetic** using Python's standard-library `fractions.Fraction`:
   - Exact rational cohort shares $p_c \in \mathbb{Q}_{>0}$ summing to $1$.
   - Exact rational estimator weights $w_{c,t} \in \mathbb{Q}$ verified to satisfy cohort FE sums $= 0$, time FE sums $= 0$, and $w_{c,t} = v_{c,t}$ on $\Omega_1$ **with zero error** (`Fraction(0)`).
   - Exact rational adversary $\delta \in \mathbb{Q}$ (primal witness) verified to satisfy $|\delta_{c,t}| \le \varepsilon$ for $t < g_c$ and $|\Delta^2 \delta_{c,t}| \le M$ **with exact rational inequalities**.
   - Exact rational dual variables (for upper-bound / optimality certificates) verified to satisfy dual feasibility **exactly** and strong duality (`primal_obj == dual_obj`) **exactly** in `fractions.Fraction`.
3. Numerical (IEEE-754 float64) routines such as quadratic Minimax-MSE optimization must still satisfy strict numerical tolerances (`< 1e-11` for linear invariance/unbiasedness, `< 1e-8` for KKT / saddle-point optimality gaps) and cross-check against exact-rational primal bias evaluations.

## 4. Required Campaign Artifacts

Each campaign directory `campaigns/<campaign_slug>/` must contain:
- `SPEC.md` — Formal specification (immutable anchor).
- `oracle.py` — Independent deterministic oracle (immutable anchor).
- `verify.py` — Self-contained verification runner outputting `verification.json`.
- `verification.json` — Machine-readable verification ledger including SHA-256 checksums and exact-rational certificates.
- `PROOF.md` — Complete mathematical proof or exact-rational counterexample certificate, plus derivation of all theorems and dualities.
- `PRIOR_AUDIT.md` — Prior-art and literature check to confirm novelty, exact alignment with cited papers, and non-duplication.
- `MORNING_REPORT.md` — Concise executive briefing highlighting headline findings, exact numbers, and specific audit questions for the external referee.

## 5. Verification Status Badges (`README.md`)

In the root `README.md` Results table, verification badges must strictly reflect repository state and are enforced by `scripts/check_readme_verification.py`:
- `✅` — Full Lean 4 machine-checked formalization + `verification.json` `PASS` + `ROOT_REVIEW.md` `APPROVED_FOR_MAIN`.
- `🟢` — Partial Lean 4 formalization + computer-assisted certificate + `PASS` + `APPROVED_FOR_MAIN`.
- `🟡` — Exact-rational (`fractions.Fraction`) / certified LP computer-assisted proof + `PASS` + `APPROVED_FOR_MAIN` (no Lean formalization).
- `🧪` — Exact-rational verified on `research`, awaiting external referee audit (`PENDING_EXTERNAL_AUDIT` in `ROOT_REVIEW.md`).
- `⬜` — Audited written proof + cross-check script, or in-progress entry.
- `★` — Optional suffix for outside human confirmation.

Agents MUST run `.venv/bin/python scripts/check_readme_verification.py` before every commit.

## 6. Compute & Isolation Rules

- Use pure CPU Python in the repository-local `.venv` (`numpy`, `scipy`, `matplotlib`, Python stdlib).
- Do not depend on external LLM APIs, local GPU/Ollama services, or files outside this repository during verification.
