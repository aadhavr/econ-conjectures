# Solved conjectures in econometrics and mechanism design

Proofs, exact-rational counterexamples, and sharp minimax bounds in econometric theory, causal inference, and mechanism design. Includes reproducible verification code and independent audit trails.

Curated by Aadhav Rajesh with Gemini 4 Neon and Claude audits.

## Results

| Problem | Verification |
| :--- | :---: |
| 1. [Staggered-DiD worst-case bias (`CS-NT` vs. `BJS`) and Minimax-MSE](campaigns/econ_004_did_minimax/PROOF.md) | 🟢 |

![Staggered-DiD Worst-Case Bias Mechanism and Certified Minimax-RMSE Frontier](campaigns/econ_004_did_minimax/fig_econ_004_showdown.png)

## Open problems & current research

- **$C = 2$ dominance (`CS-NT` vs. `BJS`):** For balanced staggered panels with $C = 2$ treated cohorts, does $\mathrm{WorstCaseBias}(\text{CS-NT}) \le \mathrm{WorstCaseBias}(\text{BJS})$ hold universally at $M = 0$ (and $M > 0$)? Over 100,000 random $M = 0$ draws found zero reversals, but the claim remains unproven.
- Active exploration and unverified drafts live on the [`research`](../../tree/research) branch. Only audited results recorded in [`ROOT_REVIEW.md`](ROOT_REVIEW.md) are promoted to `main`.

## Verification

- `✅` — Full Lean 4 formalization (`sorry`-free) + audited.
- `🟢` — Partial Lean 4 formalization + computer-assisted certificate + audited.
- `🟡` — Exact-rational (`fractions.Fraction`) / certified LP & saddle-point computer-assisted proof + audited.
- `⬜` — Audited written proof + cross-check script (or in-progress entry).
- `★` — Independent outside human confirmation.

Reproduce every exact-rational certificate, figure, and receipt byte-for-byte from a clean clone:

```bash
make venv && make all
make lean   # Lean 4 proofs and axiom audit (needs elan)
```

## Layout

- [`campaigns/econ_004_did_minimax/`](campaigns/econ_004_did_minimax/) — Problem spec (`SPEC.md`), immutable oracle (`oracle.py`), proofs (`PROOF.md`), prior-art & limitations notes (`PRIOR_AUDIT.md`, `LIMITS.md`, `HANDCHECKS.md`, `DEVIATIONS.md`), and verification code (`verify.py`, `verification.json`).
- [`ROOT_REVIEW.md`](ROOT_REVIEW.md) — Independent referee audit log and immutable file checksums.
- [`scripts/check_readme_verification.py`](scripts/check_readme_verification.py) — Automated README and receipt integrity gate.
- [`AGENTS.md`](AGENTS.md) — Repository governance rules.

## Precise scope

- Lean 4 ([`lean/`](lean/)) covers Lemma 1, Proposition 1 (without uniqueness), Theorem 1 and Witnesses 1A/1B/3. Witnesses 2A/2B, Minimax-MSE, the RMSE frontier and pinned sensitivity are Python-only.
- Results on `ECON-004` use the pre-trend-bounded smoothness set $\Delta(\varepsilon, M)$ ($|\delta_{c,t}| \le \varepsilon$ for $t < g_c$ and $|\Delta^2 \delta_{c,t}| \le M$), distinct from pure Rambachan–Roth $\Delta^{\mathrm{SD}}(M)$ with pinned $\delta_{c, g_c - 1} = 0$.
- The $C = 3$ counterexamples (`BJS < CS-NT`) are exact in `fractions.Fraction` but economically tiny ($\approx 0.01\%$–$0.02\%$ at $M = 0$, long horizons $T \in \{80, 200\}$, small $M/\varepsilon$). Under reference pinning ($\delta_{c, g_c - 1} = 0$), $M = 0$ witnesses survive while positive-$M$ witnesses 1B/2B reverse at their stated $M$ (persisting at $M/2$).
- Variance and RMSE frontiers assume balanced panels with homoskedastic, serially uncorrelated errors. Full caveats are in [`LIMITS.md`](campaigns/econ_004_did_minimax/LIMITS.md) and [`ROOT_REVIEW.md`](ROOT_REVIEW.md).

## Primary sources & citation

Key references: Callaway & Sant'Anna (2021, *JoE*), Borusyak, Jaravel & Spiess (2024, *REStud*), Rambachan & Roth (2023, *REStud*), Armstrong & Kolesár (2018, *Econometrica*; 2021, *QE*), Roth et al. (2023, *JoE*), and Marcus & Sant'Anna (2021, *JAERE*).

```bibtex
@misc{rajesh2026econ_conjectures,
  author       = {Rajesh, Aadhav},
  title        = {Solved Conjectures in Econometrics and Mechanism Design},
  year         = {2026},
  howpublished = {\url{https://github.com/aadhavr/econ-conjectures}}
}
```
