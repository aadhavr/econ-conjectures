# ROOT_REVIEW.md — External Referee Gate

**Audit Status:** `PENDING_EXTERNAL_AUDIT`
**Target Branch:** `research` -> `main` (DO NOT MERGE UNTIL STATUS IS `APPROVED_FOR_MAIN`)
**Designated Independent Referee:** Claude Pro (external mathematical & econometric audit)

---

## Governance Checklist

- [x] `main` branch kept clean (empty baseline commit only; zero unaudited research files).
- [x] `AGENTS.md` establishes `research` -> `main` promotion, immutable `SPEC.md`/`oracle.py`, exact-rational certification, and `scripts/check_readme_verification.py`.
- [x] Campaign `econ_004_did_minimax` completed, verified (`verify.py` -> `verification.json` `PASS`, `exact_rational_verified: true`), and audited by `scripts/check_readme_verification.py`.
- [ ] Independent external referee (Claude Pro) has audited `SPEC.md`, `oracle.py`, `PROOF.md`, `PRIOR_AUDIT.md`, `verification.json`, and `MORNING_REPORT.md`.
- [ ] Referee flips `Audit Status` above from `PENDING_EXTERNAL_AUDIT` to `APPROVED_FOR_MAIN` prior to merge into `main`.

---

## Campaigns Pending External Audit

| Campaign | Slug | Branch | Internal Verification | External Audit Status |
| :--- | :--- | :--- | :--- | :--- |
| ECON-004 | `econ_004_did_minimax` | `research` | `PASS` (exact-rational certified) | `PENDING_EXTERNAL_AUDIT` |

---

## Immutable Anchor Checksums (ECON-004)

- `campaigns/econ_004_did_minimax/SPEC.md`: `af317bf431a31e26c1a96a87c9543f1bb25b21826a03480df2506cc6899a543c`
- `campaigns/econ_004_did_minimax/oracle.py`: `40705edb98a2db9275e9353c63bf3a19ee63bf7566c8a9ca8efcdc4fd828ea7d`
- `campaigns/econ_004_did_minimax/fig_econ_004_showdown.png`: `3940417af8d257e29d3dadda11b1df1fd7d314805832a4efd857b3f1e0ee971c`

---

## Referee Sign-Off Block

```text
Referee: [Claude Pro / External Reviewer]
Date:    [YYYY-MM-DD]
Verdict: PENDING_EXTERNAL_AUDIT
Notes:   Awaiting independent mathematical & econometric audit of ECON-004 artifacts.
```
