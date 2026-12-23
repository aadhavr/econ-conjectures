# Campaign ECON-004: Independent Hand Checks (`HANDCHECKS.md`)

Closed-form pencil-and-paper checks verifying key formulas independently of LP solvers or `oracle.py`.

---

## 1. $C = 1$ Ordering (`Minimax-Bias < CS-NT < BJS`) at $T = 3, g = (2), p = (\frac{1}{2}, \frac{1}{2}), \varepsilon = 1, M = \frac{1}{10}$

- Treated cell: $(1, 2)$ only, so $v_{1,2} = 1$. Cohort 1 weights must sum to $0$ with $w_{1,2} = 1$.
- **Weights on Cohort 1 $(w_{1,0}, w_{1,1}, w_{1,2})$:**
  - `Minimax-Bias`: $D_2^\top (1) = (1, -2, 1)$. Bias $= \delta_{1,2} - 2\delta_{1,1} + \delta_{1,0} = \Delta^2 \delta_{1,1} \in [-M, M] \implies \mathrm{WCB} = M = \frac{1}{10}$.
  - `CS-NT`: $(0, -1, 1)$. Bias $= (\delta_{1,1} - \delta_{1,0}) + \Delta^2 \delta_{1,1}$. Maximized by $\delta_1 = (-1, +1, 3 + \frac{1}{10}) \implies \mathrm{WCB} = 2\varepsilon + M = 2 + \frac{1}{10} = \frac{21}{10}$.
  - `BJS`: By Cauchy-Schwarz minimizing $\left(\frac{1}{p_1} + \frac{1}{p_0}\right)(w_{1,0}^2 + w_{1,1}^2)$ subject to $w_{1,0} + w_{1,1} = -1$, $w_1 = (-\frac{1}{2}, -\frac{1}{2}, 1)$. Bias $= \frac{3}{2}(\delta_{1,1} - \delta_{1,0}) + \Delta^2 \delta_{1,1}$. Maximized on the same $\delta_1 \implies \mathrm{WCB} = 3\varepsilon + M = 3 + \frac{1}{10} = \frac{31}{10}$.
- **Check:** $\frac{1}{10} < \frac{21}{10} < \frac{31}{10}$ — matches `verification.json` (`theorem_1_c1_spot_checks[0]`) identically.

---

## 2. Minimal `CS-NYT < CS-NT` Witness ($C = 2, T = 4, g = (2, 3), p = (\frac{1}{10}, \frac{9}{20}, \frac{9}{20}), \varepsilon = 1, M = 10$)

- Post-treatment cell count weights: $S_1 = \frac{9}{20}\cdot 2 + \frac{9}{20}\cdot 1 = \frac{27}{20}$, so $v_1 = v_2 = \frac{1}{3}$ per treated cell ($v_{1,\bullet} = \frac{2}{3}$, $v_{2,\bullet} = \frac{1}{3}$).
- **`CS-NT`:**
  - Cohort 1 ($g_1 = 2$): $w_1 = (0, -\frac{2}{3}, \frac{1}{3}, \frac{1}{3})$, entering slope $s^*_1 = 2\varepsilon = 2$, $q^*_1 = (1, \frac{1}{3})$, so $\mathrm{WCB}_1 = 1\cdot 2 + (1 + \frac{1}{3})\cdot 10 = 2 + \frac{40}{3} = \frac{46}{3}$.
  - Cohort 2 ($g_2 = 3$): $w_2 = (0, 0, -\frac{1}{3}, \frac{1}{3})$, entering slope $s^*_2 = \min(2\varepsilon, \varepsilon + \frac{M}{2}) = 2$, $q^*_2 = (0, \frac{1}{3})$, so $\mathrm{WCB}_2 = \frac{1}{3}\cdot 2 + \frac{1}{3}\cdot 10 = 4$.
  - Total `CS-NT` $= \frac{46}{3} + 4 = \frac{58}{3}$.
- **`CS-NYT`:** Cohort 1 is unchanged ($\mathrm{WCB}_1 = \frac{46}{3}$). At $t = 2$, not-yet-treated pool is $\{0, 2\}$ with shares $(\frac{1}{10}, \frac{9}{20})$, so Cohort 2 receives share $\frac{9/20}{11/20} = \frac{9}{11}$ of Cohort 1's $t=2$ comparison $(-\frac{1}{3}\text{ at }t=2,\; +\frac{1}{3}\text{ at }t=1)$:
  $$w^{\text{CS-NYT}}_2 = \left(0,\; +\frac{3}{11},\; -\frac{1}{3} - \frac{3}{11},\; \frac{1}{3}\right) = \left(0,\; \frac{3}{11},\; -\frac{20}{33},\; \frac{1}{3}\right).$$
  Notice $w^{\text{CS-NYT}}_2 = \frac{1}{3} D_2^\top e_2 + \left(0, -\frac{2}{33}, \frac{2}{33}, 0\right)$! Hence $\mathrm{WCB}_2 = \frac{1}{3} M + \frac{4}{33}\varepsilon = \frac{10}{3} + \frac{4}{33} = \frac{38}{11}$.
  - Total `CS-NYT` $= \frac{46}{3} + \frac{38}{11} = \frac{620}{33} < \frac{638}{33} = \frac{58}{3}$. Matches Witness 3 identically.

---

## 3. Counterexample to Naive $C = 2$ Premise ($-W^{\text{BJS}}_{2,2} \le v_1$)

- Panel: $T = 6, g = (2, 4), p = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$. Treated cells: Cohort 1 has $4$ cells, Cohort 2 has $2$ cells, so $v_1 = v_2 = \frac{1}{6}$.
- Symmetry of $\Omega_0$ reduces time effects to three blocks: $\gamma_A$ ($t \in \{0, 1\}$, 2 periods), $\gamma_B$ ($t \in \{2, 3\}$, 2 periods), $\gamma_C$ ($t \in \{4, 5\}$, 2 periods). Solving the exact $6 \times 6$ BJS normal equations gives $-W^{\text{BJS}}_{2,2} = -W^{\text{BJS}}_{2,3} = \frac{5}{24} > \frac{4}{24} = v_1$, refuting the naive $p_0 \to 0$ heuristic $-W_{2,t} \le v_1$.

---

## 4. Staggered Panel Where BJS Has Zero Positive Pre-Weights on Cohort 2

- Panel: $T = 6, g = (2, 4), p = (\frac{49}{100}, \frac{1}{100}, \frac{1}{2})$. Cohort 1 is tiny ($p_1 = 0.01$) relative to Cohort 2 ($p_2 = 0.50$), so the control-group adjustment absorbed by Cohort 2 during $t \in \{2, 3\}$ is too small to flip its early pre-weights positive.
- Exact BJS Cohort 2 pre-weights: $W^{\text{BJS}}_{2, 0..3} = \left(-\frac{100}{429},\; -\frac{100}{429},\; -\frac{425}{1716},\; -\frac{425}{1716}\right) < 0$ (verified in `verify.py`). Hence staggered `BJS` *can* (not *always*) generate positive pre-weights on later cohorts.

---

## 5. Reference Pinning ($\delta_{c, g_c - 1} = 0$): Exact $M = 0$ Halving & Witness 1B/2B Behavior

- **Exact halving at $M = 0$:** When $M = 0$, every feasible path is affine, $\delta_{c,t} = b_c(t - (g_c - 1))$. Under symmetric $|\delta_{\text{pre}}| \le \varepsilon$, $|b_c| \le \frac{2\varepsilon}{g_c - 1}$; under pinned $\delta_{c, g_c - 1} = 0$, $|b_c| \le \frac{\varepsilon}{g_c - 1} = \frac{1}{2}\cdot\frac{2\varepsilon}{g_c - 1}$. Hence pinning $\delta_{c, g_c - 1} = 0$ halves every estimator's $M = 0$ worst-case bias identically.
- **No general $M > 0$ rescaling identity:** For $M > 0$, $\mathrm{WCB}_{\text{pin}}(\varepsilon, M/2) = \frac{1}{2}\mathrm{WCB}_{\text{sym}}(\varepsilon, M)$ does **not** hold in general, because a non-monotone pinned pre-path such as $\delta_{\text{pre}} = (-1, 1, 0)$ ($\varepsilon = 1$) already has pre-period range $2\varepsilon$ (so doubling gives range $4\varepsilon > 2\varepsilon$; e.g., it fails at $T = 10, g = (2, 8), p = (\frac{5}{22}, \frac{9}{22}, \frac{4}{11}), M = 2$ for `CS-NYT`).
- **Behavior on Witnesses 1B and 2B specifically:** On Witnesses 1B and 2B (where $M/\varepsilon \le 10^{-3}$ is tiny and the optimal pre-period paths are monotone in $[-\varepsilon, 0]$), evaluating $\Delta_{\text{pin}}(\varepsilon, M/2)$ reproduces $\frac{1}{2}$ of the symmetric $\Delta(\varepsilon, M)$ bias difference numerically (checked in `verify.py`), so persistence at $M/2$ reflects this witness-specific rescaling rather than independent robustness.
