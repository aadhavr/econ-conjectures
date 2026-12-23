# Econometrics Conjectures (`econ_conjectures`)

An oracle-first theoretical and computational econometrics discovery repository modeled on Cinna Davis's [`solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) governance workflow. Every discrete theorem, inequality, and counterexample is verified in **exact rational arithmetic (`fractions.Fraction`)** against an anchored `SPEC.md` and `oracle.py` (with any post-audit amendments logged in `DEVIATIONS.md`), developed on `research`, and gated by independent external review in [`ROOT_REVIEW.md`](ROOT_REVIEW.md) before promotion to `main`.

## Campaigns

| Campaign | Slug | Conjecture / Problem | Verdict | Verified |
| :--- | :--- | :--- | :--- | :---: |
| ECON-004 | `econ_004_did_minimax` | Modern Staggered-DiD Worst-Case Bias (`CS-NT` vs `BJS`) & Minimax-MSE Showdown under Pre-Trend-Bounded Smoothness Set $\Delta(\varepsilon, M)$ | **DISPROVED** by exact-rational $C=3$ witnesses ($M=0$ & small $M>0$, tiny margins $0.003\%$–$0.020\%$; under pinned $\delta_{g-1}=0$, 1B/2B reverse at stated $M$ and persist at $M/2$ via witness-specific $1/2$ rescaling); **PROVED** for non-positive pre-weights & $C=1$ (`CS-NT` $<$ `BJS`); $C=2$ open | ✅ |

*Badge legend (enforced by [`scripts/check_readme_verification.py`](scripts/check_readme_verification.py)): `✅` = exact-rational verified + externally audited (`APPROVED_FOR_MAIN`); `🧪` = exact-rational verified on `research`, awaiting external referee (`PENDING_EXTERNAL_AUDIT`); `⬜` = in progress.*

## Campaign ECON-004 Highlights

- **Exact-Rational Resolution & Audit Trail:** [`PROOF.md`](campaigns/econ_004_did_minimax/PROOF.md) | [`MORNING_REPORT.md`](campaigns/econ_004_did_minimax/MORNING_REPORT.md) | [`PRIOR_AUDIT.md`](campaigns/econ_004_did_minimax/PRIOR_AUDIT.md) | [`DEVIATIONS.md`](campaigns/econ_004_did_minimax/DEVIATIONS.md) | [`HANDCHECKS.md`](campaigns/econ_004_did_minimax/HANDCHECKS.md) | [`LIMITS.md`](campaigns/econ_004_did_minimax/LIMITS.md)
- **Specification & Oracle Anchors:** [`SPEC.md`](campaigns/econ_004_did_minimax/SPEC.md) | [`oracle.py`](campaigns/econ_004_did_minimax/oracle.py)
- **Verification Ledger & Flagship Chart:** [`verification.json`](campaigns/econ_004_did_minimax/verification.json) | [`fig_econ_004_showdown.png`](campaigns/econ_004_did_minimax/fig_econ_004_showdown.png)

## Quick Verification

```bash
# On a fresh clone, create .venv with pinned dependencies first:
# python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
make all
```
