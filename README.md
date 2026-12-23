# Econometrics Conjectures (`econ_conjectures`)

An oracle-first theoretical and computational econometrics discovery repository modeled on Cinna Davis's [`solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) governance workflow. Every discrete theorem, inequality, and counterexample is verified in **exact rational arithmetic (`fractions.Fraction`)** against an immutable `SPEC.md` and `oracle.py`, developed on `research`, and gated by independent external review in [`ROOT_REVIEW.md`](ROOT_REVIEW.md) before promotion to `main`.

## Campaigns

| Campaign | Slug | Conjecture / Problem | Verdict | Verified |
| :--- | :--- | :--- | :--- | :--- |
| ECON-004 | `econ_004_did_minimax` | Modern Staggered-DiD Worst-Case Bias (`CS-NT` vs `BJS`) & Minimax-MSE Showdown under Symmetric Rambachan-Roth $(\varepsilon, M)$ Bounds | **DISPROVED** for staggered $C \ge 3$ (exact-rational witnesses at $M=0$ & $M>0$); **PROVED** for $C = 1$ & non-positive pre-weights | 🧪 |

*Badge legend (enforced by [`scripts/check_readme_verification.py`](scripts/check_readme_verification.py)): `✅` = exact-rational verified + externally audited (`APPROVED_FOR_MAIN`); `🧪` = exact-rational verified on `research`, awaiting external referee (`PENDING_EXTERNAL_AUDIT`); `⬜` = in progress.*

## Campaign ECON-004 Highlights

- **Exact-Rational Resolution:** [`PROOF.md`](campaigns/econ_004_did_minimax/PROOF.md) | [`MORNING_REPORT.md`](campaigns/econ_004_did_minimax/MORNING_REPORT.md) | [`PRIOR_AUDIT.md`](campaigns/econ_004_did_minimax/PRIOR_AUDIT.md)
- **Immutable Anchors:** [`SPEC.md`](campaigns/econ_004_did_minimax/SPEC.md) | [`oracle.py`](campaigns/econ_004_did_minimax/oracle.py)
- **Verification Ledger & Showdown Chart:** [`verification.json`](campaigns/econ_004_did_minimax/verification.json) | [`fig_econ_004_showdown.png`](campaigns/econ_004_did_minimax/fig_econ_004_showdown.png)

## Quick Verification

```bash
.venv/bin/python campaigns/econ_004_did_minimax/verify.py
.venv/bin/python scripts/check_readme_verification.py
```
