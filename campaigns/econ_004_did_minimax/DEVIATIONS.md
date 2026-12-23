# Campaign ECON-004: Deviations & Anchor Amendment Log (`DEVIATIONS.md`)

- **2026-12-23 (`5dbb5ab`):** Initial commit bundled `SPEC.md` (`af317bf4...`), `oracle.py` (`40705edb...`), and results together; pre-search locking is not git-verifiable.
- **2026-12-23 (`7da87e7`, `SPEC.md` -> `da5a398742856dab4f0601dc66cf347590db9504f85fab72c10d691ae2e3df73`):** Clarified $\Delta(\varepsilon, M)$ naming, i.i.d. error scope, and 2-panel figure + one-sided `< 1e-8` deliverables (model unchanged).
- **2026-12-23 (`7da87e7`, `oracle.py` -> `6a22276824251e8c31fdc46c7414423fa4b2141c39dd4fc31db6fcc8c1c1154d`):** Tightened HiGHS tolerances (`1e-10`/`1e-12`), upgraded Minimax-MSE to Simplicial Decomposition, added exact simplex fallback & pinned LP helper.
- **2026-12-23 (`7da87e7`, `fig_econ_004_showdown.png` -> `68e850c08f86b108d062fe6c0fcfca208a6009594df41d5a240267123f76af49`):** Replaced Panel (c) sign-flip chart (`3940417a...`) with 2-panel Theorem 2 mechanism + 3-regime frontier figure.
- **2026-12-23 (`ed0b789`, `fig_econ_004_showdown.png` -> `b87819915972b9404bca02453a056cdfa3e247ee81b3fe3cede3e6937488e384`):** Fixed frontier count label to `52`, added unpinned $M>0$ footnote, dropped `elapsed_seconds` from `verification.json` (`SPEC.md`/`oracle.py` unchanged).
