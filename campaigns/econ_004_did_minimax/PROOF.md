# Campaign ECON-004: Mathematical Proofs & Exact-Rational Certificates (`PROOF.md`)

**Campaign:** `econ_004_did_minimax` — Modern Staggered-DiD Worst-Case Bias & Minimax-MSE Showdown  
**Primary Conjecture Verdict:** **`DISPROVED_BY_EXACT_RATIONAL_C3_WITNESSES__PROVED_FOR_NONPOS_PREWEIGHTS_AND_C1`** — The universal conjecture $\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M) \le \mathrm{WorstCaseBias}(\text{BJS}; \varepsilon, M)$ is **disproved** by explicit exact-rational $C = 3$ witnesses at both $M = 0$ and small $M > 0$ (with tiny relative margins of $0.003\%$–$0.020\%$ on long, skewed panels), while **proved** for all estimators with non-positive pre-treatment weights and in particular for all single-cohort panels ($C = 1$, where `CS-NT` $<$ `BJS` strictly for $\varepsilon > 0$, though `Minimax-Bias` strictly beats `CS-NT`). The $C = 2$ case remains an explicit **Open Conjecture**, and universal extension to arbitrary $C > 3$ is not claimed or proved here.

---

## 1. Exact Duality & Closed-Form Minimax-Bias Characterization

Let $\mathcal{P} = (T, g, p)$ be a balanced staggered-adoption panel as defined in [`SPEC.md`](SPEC.md), with $t \in \{0, \dots, T-1\}$, $2 \le g_1 < \dots < g_C \le T - 1$, $p_c > 0$, $\sum_{c=0}^C p_c = 1$, and overall post-treatment ATT target weights $v_{c,t} = p_c / S_1$ on $\Omega_1$. Let $\Delta(\varepsilon, M)$ denote the pre-trend-bounded smoothness set ($|\delta_{c,t}| \le \varepsilon$ for $t < g_c$, $|\Delta^2 \delta_{c,t}| \le M$, $\delta_{0,t} \equiv 0$).

### Lemma 1 (Compactness & Per-Cohort Dual Decomposition)
For any admissible estimator $W \in \mathcal{W}(\mathcal{P})$ and $\varepsilon \ge 0, M \ge 0$:
1. Because $g_c \ge 2$ for every treated cohort $c \in \{1, \dots, C\}$, both $t = 0$ and $t = 1$ lie in the pre-treatment window $\{0, \dots, g_c - 1\}$. Hence $|\delta_{c,0}| \le \varepsilon$ and $|\delta_{c,1}| \le \varepsilon$ bound the initial slope $|\delta_{c,1} - \delta_{c,0}| \le 2\varepsilon$, and $|\Delta^2 \delta_{c,t}| \le M$ bounds every subsequent $\delta_{c,t}$. Therefore $\Delta(\varepsilon, M) = \{0\}^T \times \prod_{c=1}^C \Delta_c(\varepsilon, M)$ is nonempty, compact, convex, and centrally symmetric.
2. Since $\delta_{0,t} \equiv 0$ and the constraints decouple across cohorts $c = 1, \dots, C$:
   $$\mathrm{WorstCaseBias}(W; \varepsilon, M) = \sum_{c=1}^C \max_{\delta_c \in \Delta_c(\varepsilon, M)} w_c^\top \delta_c = \sum_{c=1}^C \min_{u_c \in \mathbb{R}^{g_c},\; q_c \in \mathbb{R}^{T-2}} \Big(\varepsilon \|u_c\|_1 + M \|q_c\|_1\Big) \quad \text{s.t.} \quad P_c^\top u_c + D_2^\top q_c = w_c,$$
   where $P_c \in \mathbb{R}^{g_c \times T}$ selects pre-periods $0, \dots, g_c - 1$ and $(D_2 x)_k = x_{k+2} - 2x_{k+1} + x_k$ ($k = 0, \dots, T - 3$).

*Proof.* Weak duality follows immediately from Hölder's inequality: for any $(u_c, q_c)$ with $P_c^\top u_c + D_2^\top q_c = w_c$ and any $\delta_c \in \Delta_c(\varepsilon, M)$,
$$w_c^\top \delta_c = u_c^\top (P_c \delta_c) + q_c^\top (D_2 \delta_c) \le \varepsilon \|u_c\|_1 + M \|q_c\|_1.$$
Since $\Delta_c(\varepsilon, M)$ is nonempty and compact, the primal LP is feasible and bounded, so LP strong duality attains equality. $\blacksquare$

### Proposition 1 (Irreducible Curvature Floor & Unique Closed-Form Minimax-Bias Estimator)
For every admissible $W \in \mathcal{W}(\mathcal{P})$ and every dual-feasible $(u_c, q_c)$:
1. Because $(P_c^\top u_c)_t = 0$ and $w_{c,t} = v_{c,t}$ for all $t \ge g_c$, backward substitution from $t = T - 1$ down to $t = g_c$ uniquely determines the post-treatment dual multipliers:
   $$q^*_{c, k} := \sum_{t = k + 2}^{T - 1} (t - k - 1)\, v_{c, t} > 0 \qquad \forall k \in \{g_c - 2, \dots, T - 3\}.$$
2. Consequently, every admissible estimator satisfies the universal lower bound:
   $$\mathrm{WorstCaseBias}(W; \varepsilon, M) \ge B_{\min}(M) := M \sum_{c=1}^C \sum_{k = g_c - 2}^{T - 3} q^*_{c,k} = M \sum_{c=1}^C \sum_{t = g_c}^{T - 1} \frac{(t - g_c + 1)(t - g_c + 2)}{2}\, v_{c,t}.$$
3. Setting $q_{c, k} = 0$ for $k < g_c - 2$, $q_{c, k} = q^*_{c, k}$ for $k \ge g_c - 2$, $u_c = 0$, $W^{\mathrm{MM\text{-}Bias}}_{c,\cdot} = D_2^\top q^*_c$ for $c \ge 1$, and $W^{\mathrm{MM\text{-}Bias}}_{0,t} = -\sum_{c=1}^C W^{\mathrm{MM\text{-}Bias}}_{c,t}$ yields an admissible estimator achieving $\mathrm{WorstCaseBias}(W^{\mathrm{MM\text{-}Bias}}; \varepsilon, M) = B_{\min}(M)$ **identically, independent of $\varepsilon \ge 0$**. Moreover, for $\varepsilon > 0, M > 0$, this estimator is **unique**.

*Proof.* Since $D_2 \mathbf{1} = 0$, $\sum_{t=0}^{T-1} (D_2^\top q^*_c)_t = 0$, and $(D_2^\top q^*_c)_t = v_{c,t}$ for $t \ge g_c$ by construction. Setting $W_{0,t} = -\sum_{c=1}^C W_{c,t}$ enforces both time FE invariance and cohort-$0$ FE invariance ($\sum_t W_{0,t} = -\sum_{c=1}^C \sum_t W_{c,t} = 0$). Equality in $\varepsilon \|u_c\|_1 + M \sum_{k < g_c - 2} |q_{c,k}| + B_{\min}(M) \ge B_{\min}(M)$ holds iff $u_c = 0$ and $q_{c,k} = 0$ for all $k < g_c - 2$, proving uniqueness for $\varepsilon, M > 0$. $\blacksquare$

*Corollary (Zero-Pre-Trend Collapse):* When $\varepsilon = 0$, every admissible estimator $W \in \mathcal{W}(\mathcal{P})$ — including `CS-NT`, `CS-NYT`, `BJS`, and `Minimax-Bias` — attains the exact same worst-case bias $B_{\min}(M)$.

---

## 2. Theorem 1: Non-Positive Pre-Weight Dominance of `CS-NT` (and $C = 1$ Dominance Over `BJS`)

> **Scope clarification:** Theorem 1 (structurally a concise extremal-path lemma) proves that `CS-NT` dominates every admissible estimator with *non-positive pre-treatment weights* on treated cohorts, and hence dominates `BJS` on every $C = 1$ panel. It does **not** claim that `CS-NT` is minimax-bias optimal at $C = 1$: `Minimax-Bias` (which places strictly positive weight at $t = g_1 - 2$ and extra negative weight at $t = g_1 - 1$) strictly beats `CS-NT` even at $C = 1$ (e.g., for $T = 3, g = (2), p = (\frac{1}{2}, \frac{1}{2}), \varepsilon = 1, M = \frac{1}{10}$, exact worst-case biases are `Minimax-Bias` $= \frac{1}{10} = 0.1 < \frac{21}{10} = 2.1 =$ `CS-NT` $< \frac{31}{10} = 3.1 =$ `BJS`, certified in [`verification.json`](verification.json)).

### Theorem 1 (Non-Positive Pre-Weight Dominance of `CS-NT` and $C = 1$ Dominance Over `BJS`)
Let $W \in \mathcal{W}(\mathcal{P})$ be any admissible linear estimator whose pre-treatment weights on treated cohorts are all non-positive:
$$W_{c,t} \le 0 \qquad \forall c \in \{1, \dots, C\},\; \forall t \in \{0, \dots, g_c - 1\}.$$
Then for **all** $\varepsilon \ge 0$ and $M \ge 0$:
$$\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M) \le \mathrm{WorstCaseBias}(W; \varepsilon, M).$$
In particular, for **every single-treated-cohort panel ($C = 1$)**, $W^{\text{BJS}}_{1,t} = -v_{1,\bullet}/g_1 < 0$ for all $t < g_1$, so:
$$\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M) < \mathrm{WorstCaseBias}(\text{BJS}; \varepsilon, M) \qquad \forall \varepsilon > 0,\; \forall M \ge 0.$$

*Proof.* Fix any treated cohort $c \in \{1, \dots, C\}$. For `CS-NT`, $W^{\text{CS-NT}}_{c,t} = v_{c,t}$ on $t \ge g_c$, $W^{\text{CS-NT}}_{c, g_c - 1} = -v_{c,\bullet}$, and $W^{\text{CS-NT}}_{c,t} = 0$ on $t < g_c - 1$. Expanding post-treatment values recursively from $(g_c - 2, g_c - 1)$ via second differences $d_{c,k} = \Delta^2 \delta_{c, k+1}$ ($|d_{c,k}| \le M$), for any $k = t - (g_c - 1) \ge 1$:
$$\delta_{c, g_c - 1 + k} - \delta_{c, g_c - 1} = k(\delta_{c, g_c - 1} - \delta_{c, g_c - 2}) + \sum_{j=0}^{k-1} (k - j)\, d_{c, g_c - 2 + j}.$$
Summing with $v_{c,t} > 0$, `CS-NT`'s cohort-$c$ bias is:
$$\mathrm{Bias}_c(\text{CS-NT}; \delta_c) = q^*_{c, g_c - 2}(\delta_{c, g_c - 1} - \delta_{c, g_c - 2}) + \sum_{k=g_c-2}^{T-3} q^*_{c, k}\, d_{c, k}.$$
This is maximized over $\Delta_c(\varepsilon, M)$ by setting $d_{c,k} = +M$ for all $k \ge g_c - 2$ and choosing pre-treatment values $(\delta^*_{c,0}, \dots, \delta^*_{c, g_c - 1}) \in [-\varepsilon, \varepsilon]^{g_c}$ maximizing the entering slope $\delta_{c, g_c - 1} - \delta_{c, g_c - 2}$ subject to $|\Delta^2 \delta_c| \le M$.

Let
$$r^* \in \arg\min_{1 \le r \le g_c - 1} \left(\frac{2\varepsilon}{r} + \frac{r-1}{2} M\right), \qquad s^* := \frac{2\varepsilon}{r^*} + \frac{r^*-1}{2} M \ge 0.$$
Any feasible $\delta_c \in \Delta_c(\varepsilon, M)$ satisfies $\delta_{c, g_c - 1} - \delta_{c, g_c - 2} \le s^*$ (for if $s > s^*$, then $\delta_{c, g_c - 1 - r^*} \le \delta_{c, g_c - 1} - r^* s + \frac{r^*(r^*-1)}{2} M < \varepsilon - 2\varepsilon = -\varepsilon$, contradicting $|\delta_{c, g_c - 1 - r^*}| \le \varepsilon$). Conversely, define the explicit convex non-decreasing ramp
$$\delta^*_{c, g_c - 1 - j} := \begin{cases} \varepsilon - j s^* + \dfrac{j(j-1)}{2} M & \text{if } 0 \le j \le r^*, \\ -\varepsilon & \text{if } r^* < j \le g_c - 1. \end{cases}$$
Verify that $\delta^*_c$ attains $s^*$ and lies in $\Delta_c(\varepsilon, M)$:
1. $\delta^*_{c, g_c - 1} = +\varepsilon$, $\delta^*_{c, g_c - 1 - r^*} = -\varepsilon$, and for $1 \le j \le r^*$, the step $\delta^*_{c, g_c - 1 - j} - \delta^*_{c, g_c - j} = -s^* + (j-1)M \le -s^* + (r^*-1)M \le 0$ (comparing $r^*$ with $r^*-1$ when $r^* \ge 2$, and trivial when $r^* = 1$). Hence $-\varepsilon \le \delta^*_{c,t} \le +\varepsilon = \delta^*_{c, g_c - 1}$ for **every** $t \in \{0, \dots, g_c - 1\}$, with $\delta^*_{c, g_c - 2} = \varepsilon - s^* < \varepsilon$ whenever $\varepsilon > 0$.
2. For $1 \le j \le r^* - 1$, $\Delta^2 \delta^* = +M$; for $j > r^*$, $\Delta^2 \delta^* = 0$; and at the kink $j = r^*$ (when $r^* < g_c - 1$), comparing $r^*$ against $r^* + 1 \le g_c - 1$ gives $\frac{2\varepsilon}{r^*} \le \frac{r^* + 1}{2} M$, so $\Delta^2 \delta^* = s^* - (r^* - 1) M = \frac{2\varepsilon}{r^*} - \frac{r^* - 1}{2} M \in [0, M]$.
3. Extending post-treatment via $\Delta^2 \delta^*_{c,t} = +M$ for all $t \ge g_c - 1$ yields a feasible witness $\delta^* \in \Delta(\varepsilon, M)$ attaining $\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M)$.

Now evaluate **any** admissible $W$ with $W_{c,t} \le 0$ ($t < g_c$) on this exact same feasible witness $\delta^* \in \Delta(\varepsilon, M)$:
$$\sum_{t=0}^{g_c - 1} W_{c,t} \delta^*_{c,t} \ge \left(\sum_{t=0}^{g_c - 1} W_{c,t}\right) \delta^*_{c, g_c - 1} = -v_{c,\bullet}\,\delta^*_{c, g_c - 1} = \sum_{t=0}^{g_c - 1} W^{\text{CS-NT}}_{c,t} \delta^*_{c,t}.$$
Adding the identical post-treatment sum $\sum_{t \ge g_c} v_{c,t} \delta^*_{c,t}$ to both sides and summing over $c = 1, \dots, C$ yields:
$$\mathrm{WorstCaseBias}(W; \varepsilon, M) \ge \mathrm{Bias}(W; \delta^*) \ge \mathrm{Bias}(\text{CS-NT}; \delta^*) = \mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M).$$

**One-line derivation of BJS uniform pre-weights at $C = 1$:** When $C = 1$, time FE invariance fixes $W_{0,t} = -W_{1,t}$ for every $t$, so minimizing $\mathrm{Var}(W) = \mathrm{const} + \left(\frac{1}{p_1} + \frac{1}{p_0}\right)\sum_{t=0}^{g_1 - 1} W_{1,t}^2$ subject to cohort-1 FE invariance $\sum_{t=0}^{g_1 - 1} W_{1,t} = -v_{1,\bullet}$ yields $W^{\text{BJS}}_{1,t} = -v_{1,\bullet}/g_1 < 0$ for all $t < g_1$ uniquely by Cauchy-Schwarz. Because $W^{\text{BJS}}_{1, g_1 - 2} = -v_{1,\bullet}/g_1 < 0$ and $\delta^*_{1, g_1 - 2} < \delta^*_{1, g_1 - 1}$ for $\varepsilon > 0$, the inequality above is strict: $\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M) < \mathrm{WorstCaseBias}(\text{BJS}; \varepsilon, M)$. $\blacksquare$

### Economic & Geometric Interpretation
Theorem 1 establishes a sharp necessary condition: **no admissible estimator can beat `CS-NT` in worst-case bias without assigning a strictly positive pre-treatment weight ($W_{c,t} > 0$) to at least one treated cohort $c \in \{1, \dots, C\}$ at some $t < g_c$.** (For instance, `Minimax-Bias` assigns a positive pre-weight even on cohort $1$ at $t = g_1 - 2$.) Under staggered adoption ($C \ge 2$), **both `CS-NYT` and `BJS` can generate strictly positive early pre-treatment weights on later cohorts ($c \ge 2$)** because later cohorts serve as untreated controls for earlier cohorts during intermediate periods $g_1 \le t < g_c$. (For `BJS`, strictly positive pre-weights on later cohorts are *not* universal: e.g., at $T = 6, g = (2, 4), p = (\frac{49}{100}, \frac{1}{100}, \frac{1}{2})$, Cohort 2's exact BJS pre-weights are all strictly negative: $(-\frac{100}{429}, -\frac{100}{429}, -\frac{425}{1716}, -\frac{425}{1716})$, verified in [`verify.py`](verify.py).)

---

## 3. Theorem 2: Exact-Rational Disproof of Universal `WorstCaseBias(CS-NT) <= WorstCaseBias(BJS)` (and Open $C = 2$ Conjecture)

### Mechanism Observed in Exact-Rational $C = 3$ Witnesses
At $M = 0$, every $\delta_c \in \Delta_c(\varepsilon, 0)$ is purely linear ($\delta_{c,t} = a_c + b_c t$ with $|b_c| \le \frac{2\varepsilon}{g_c - 1}$), so:
$$\mathrm{WorstCaseBias}(W; \varepsilon, 0) = \sum_{c=1}^C \frac{2\varepsilon}{g_c - 1} \left|\sum_{t=0}^{T-1} W_{c,t}\, t\right|.$$
On cohort $1$, all periods $t \in \{0, \dots, g_1 - 1\}$ enter $\Omega_0$ symmetrically across cohorts, so `BJS` places uniform pre-weights $W^{\text{BJS}}_{1,t} = -v_{1,\bullet}/g_1$, shifting cohort $1$'s pre-treatment center of mass from $g_1 - 1$ to $(g_1 - 1)/2$ and incurring an exact penalty of $+v_{1,\bullet}\varepsilon$ over `CS-NT` at $M = 0$. On later cohorts $c \ge 2$, however, `BJS` places strictly positive weights on early pre-periods ($t < g_1$) and negative weights on intermediate periods ($g_1 \le t < g_c$), shifting each later cohort's pre-treatment center of mass forward and lowering its worst-case linear-trend bias relative to `CS-NT`.

Exact cohort-by-cohort $M = 0$ decomposition of our two primary $C = 3$ witnesses illustrates this mechanism quantitatively (all exact `Fraction` values verified in [`verify.py`](verify.py)):
- **Witness 1A ($T = 80, g = (2, 5, 14), p = (0.01\%, 73\%, 13.5\%, 13.49\%)$):**
  - Cohort 1 ($g_1 = 2$): `CS-NT` $= 59.212251$, `BJS` $= 59.961774$ (**BJS penalty: $+0.749522$**).
  - Cohort 2 ($g_2 = 5$, 2 positive early BJS pre-weights $+0.08866$): `CS-NT` $= 2.532303$, `BJS` $= 2.377304$ (**BJS gain: $-0.154999$**).
  - Cohort 3 ($g_3 = 14$, 5 positive early BJS pre-weights $+0.22388, +0.03184$): `CS-NT` $= 0.604024$, `BJS` $= 0.002428$ (**BJS gain: $-0.601596$**).
  - **Net total:** $+0.749522 - 0.154999 - 0.601596 = \mathbf{-0.007072}$ (`BJS` $<$ `CS-NT`, relative margin **$-0.0113\%$**).
- **Witness 2A ($T = 200, g = (2, 8, 25), p = (1\%, 78\%, 11\%, 10\%)$):**
  - Cohort 1 ($g_1 = 2$): **BJS penalty $+0.799959$**; Cohort 2 ($g_2 = 8$): **BJS gain $-0.236906$**; Cohort 3 ($g_3 = 25$): **BJS gain $-0.594885$**; **Net total: $-0.031833$** (relative margin **$-0.0195\%$**).

By continuity of the optimal LP value in $M$, the strict inequality persists into a small neighborhood of $M > 0$ (certified below at $M = 1/2000$ and $M = 1/1000$). By contrast, `CS-NYT` leaves cohort $1$'s pre-weight untouched at $-v_{1,\bullet}$ (paying zero penalty on cohort $1$) while assigning positive early pre-weights to cohort $2$, allowing `CS-NYT` to beat `CS-NT` even at minimal $C = 2, T = 4$ (Witness 3).

### Open Conjecture 1 ($C = 2$ Case Remains Unproven)
> **Conjecture 1 (Open — $C = 2$ Dominance of `CS-NT` over `BJS`):** For every balanced staggered-adoption panel with $C = 2$ treated cohorts ($2 \le g_1 < g_2 \le T - 1$), does $\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M) \le \mathrm{WorstCaseBias}(\text{BJS}; \varepsilon, M)$ hold for all $\varepsilon \ge 0$ and $M = 0$ (and more generally all $M \ge 0$)?
>
> *Status:* **Unproven.** Exploratory random search over $C = 2$ panels found no counterexamples at $M = 0$ or $M > 0$, but no valid proof is established here. (Note: a naive $p_0 \to 0$ heuristic assuming cohort 2 absorbs at most $-v_1$ in each intermediate period $g_1 \le t < g_2$ is **false** for general shares — e.g., at $T = 6, g = (2, 4), p = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$, exact BJS weights give $-W^{\text{BJS}}_{2,2} = \frac{5}{24} > v_1 = \frac{1}{6}$ — so any valid proof for $C = 2$ must handle arbitrary interior shares $p_0 > 0$ directly.)

### Exact-Rational Counterexample Certificates (`fractions.Fraction`)

Every witness below is independently verified in **100% exact rational arithmetic** by [`verify.py`](verify.py) via [`oracle.py`](oracle.py): exact cohort FE invariance (`== Fraction(0)`), exact time FE invariance (`== Fraction(0)`), exact ATT weights (`== v_{c,t}`), exact primal feasibility of $\delta^* \in \Delta(\varepsilon, M)$, exact dual feasibility ($P_c^\top u_c + D_2^\top q_c = W_c$), and exact strong duality (`primal_obj == dual_obj` identically in `Fraction`).

| Witness | Panel $(C, T, g, p)$ | $(\varepsilon, M)$ | Exact `CS-NT` Bias | Exact `BJS` / `CS-NYT` Bias | Exact Diff (Rel. %) | Strict `<` |
| :--- | :--- | :--- | :--- | :--- | :--- | :---: |
| **1A ($C=3, T=80, M=0$)** | $g=(2,5,14)$, $p=(\frac{1}{10000},\frac{73}{100},\frac{27}{200},\frac{1349}{10000})$ | $(1,\; 0)$ | $\frac{51312319}{822991} \approx 62.348579$ | **BJS:** $\frac{1385275460}{22220757} \approx 62.341506$ | $-0.007072$ (**$-0.0113\%$**) | **TRUE** |
| **1B ($C=3, T=80, M>0$)** | Same as 1A | $(1,\; \frac{1}{2000})$ | $\frac{310440744721}{4937946000} \approx 62.868396$ | **BJS:** $\frac{209535882691}{3333113550} \approx 62.864910$ | $-0.003486$ (**$-0.0055\%$**) | **TRUE** |
| **2A ($C=3, T=200, M=0$)** | $g=(2,8,25)$, $p=(\frac{1}{100},\frac{39}{50},\frac{11}{100},\frac{1}{10})$ | $(1,\; 0)$ | $\frac{167596}{1029} \approx 162.872692$ | **BJS:** $\frac{363109550}{2229843} \approx 162.840859$ | $-0.031833$ (**$-0.0195\%$**) | **TRUE** |
| **2B ($C=3, T=200, M>0$)** | Same as 2A | $(1,\; \frac{1}{1000})$ | $\frac{8587722671}{50678250} \approx 169.455786$ | **BJS:** $\frac{3778471211}{22298430} \approx 169.450101$ | $-0.005685$ (**$-0.0034\%$**) | **TRUE** |
| **3 ($C=2, T=4$, `CS-NYT`)** | $g=(2,3)$, $p=(\frac{1}{10},\frac{9}{20},\frac{9}{20})$ | $(1,\; 10)$ | $\frac{58}{3} \approx 19.333333$ | **CS-NYT:** $\frac{620}{33} \approx 18.787879$ | $-0.545455$ (**$-2.8213\%$**) | **TRUE** |

**Explicit Disclosure of Scope & Practical Magnitude:**
- **Theoretical vs. Economic Significance:** Witnesses 1A/1B/2A/2B are **mathematically decisive disproofs** of the universal inequality $\mathrm{WorstCaseBias}(\text{CS-NT}) \le \mathrm{WorstCaseBias}(\text{BJS})$, but their economic margins are negligible: relative bias reductions are only **$0.0034\%$–$0.0195\%$**, occurring on long panels ($T = 80, 200$) with highly skewed cohort shares ($p_0 = 0.01\%$ or $1\%$; dominant cohort $73\%$–$78\%$) and very small curvature ratios ($M/\varepsilon \le 10^{-3}$).
- **Empirical Search Observation (not a theorem):** Our multi-core LP sweep in [`search.py`](search.py) / [`search_results.json`](search_results.json) evaluated 119,366 parameterizations across $T \le 20$ and found **zero** instances of $\mathrm{WorstCaseBias}(\text{BJS}) < \mathrm{WorstCaseBias}(\text{CS-NT})$. Extension of counterexamples to arbitrary $C > 3$ is not formally proved here.

### Sensitivity Check: Reference-Pinned $\delta_{c, g_c - 1} = 0$ vs. Symmetric $|\delta_{\text{pre}}| \le \varepsilon$
Because $\Delta(\varepsilon, M)$ imposes symmetric bounds $|\delta_{c,t}| \le \varepsilon$ ($t < g_c$) rather than pinning $\delta_{c, g_c - 1} = 0$, [`verify.py`](verify.py) also evaluates the reference-period-pinned set $\Delta_{\text{pin}}(\varepsilon, M) := \{\delta \in \Delta(\varepsilon, M) : \delta_{c, g_c - 1} = 0\ \forall c \ge 1\}$:
1. **Theorem 1 survives under $\Delta_{\text{pin}}(\varepsilon, M)$:** `CS-NT`'s worst-case pre-path satisfies $\delta^*_{c, g_c - 1} = 0 \ge \delta^*_{c,t}$ for all $t < g_c - 1$, so $\sum_{t < g_c} W_{c,t} \delta^*_{c,t} \ge 0 = W^{\text{CS-NT}}_{c, g_c - 1}\cdot 0$ whenever $W_{c,t} \le 0$.
2. **$M = 0$ (Witnesses 1A & 2A):** Pinning $\delta_{c, g_c - 1} = 0$ halves the admissible linear slope from $\frac{2\varepsilon}{g_c - 1}$ to $\frac{\varepsilon}{g_c - 1}$, halving every estimator's $M = 0$ worst-case bias identically (`1A`: `BJS 31.170753 < CS-NT 31.174289`; `2A`: `BJS 81.420430 < CS-NT 81.436346`). Thus the exact $C = 3$ disproof **survives** at $M = 0$.
3. **$M > 0$ (Witnesses 1B, 2B, 3 & Showcases):** Because pinning halves the $\varepsilon$-linear term while leaving the $M$-curvature term unchanged, the effective $M/\varepsilon$ ratio doubles. Consequently, **Witnesses 1B and 2B reverse sign at their stated $M$** (`BJS - CS-NT = +5.0e-5` on 1B at $M = \frac{1}{2000}$; `+1.0e-2` on 2B at $M = \frac{1}{1000}$), persisting at half curvature ($M/2 = \frac{1}{4000}$ on 1A and $\frac{1}{2000}$ on 2A, and smaller $M$), where the numerical differences (`-0.001743` and `-0.002842`) equal $\frac{1}{2}$ of the symmetric differences on these two witnesses rather than independent robustness (note: $\mathrm{WCB}_{\text{pin}}(\varepsilon, M/2) = \frac{1}{2}\mathrm{WCB}_{\text{sym}}(\varepsilon, M)$ does not hold in general for $M > 0$; see [`HANDCHECKS.md`](HANDCHECKS.md) §5). Fixed-estimator **bias orderings** remain preserved on Witness 3 (`CS-NYT` $17.727 <$ `CS-NT` $18.000$; biases $5.6\%$–$7.7\%$ smaller) and on Showcases (a)–(c) and the Frontier panel (biases $14.0\%$–$36.1\%$ smaller), while **RMSE metrics shift**: pinned Panel (b) `BJS/CS-NT` RMSE drops from `2.11x` to **`1.74x`** (below `SPEC.md`'s unpinned `2x` bar) and frontier crossovers shift from `0.067 / 0.174` to **`0.073 / 0.127`** (float64-verified in [`verify.py`](verify.py)).

---

## 4. Theorem 3: Exact Saddle-Point Duality for Minimax-MSE

### Theorem 3 (Hardest 1D Subproblem Duality for Staggered-DiD Minimax-MSE)
For $\sigma > 0$ and compact centrally symmetric $\Delta(\varepsilon, M)$, the Minimax-MSE problem
$$V^* := \min_{W \in \mathcal{W}(\mathcal{P})} \left[\left(\max_{\delta \in \Delta(\varepsilon, M)} \langle W, \delta \rangle\right)^2 + \sigma^2 \sum_{c,t} \frac{W_{c,t}^2}{p_c}\right]$$
has a unique global minimizer $W^*$ and satisfies exact minimax saddle-point equality:
$$V^* = \max_{\delta \in \Delta(\varepsilon, M)} \min_{W \in \mathcal{W}(\mathcal{P})} \left[\langle W, \delta \rangle^2 + \sigma^2 \sum_{c,t} \frac{W_{c,t}^2}{p_c}\right] = \sigma^2\,\mathrm{Var}(W^{\text{BJS}}) + \max_{\delta \in \Delta(\varepsilon, M)} \frac{\sigma^2\,\langle W^{\text{BJS}}, \delta \rangle^2}{\sigma^2 + \delta^\top Q \delta}.$$

**Explicit definition of $Q \succeq 0$:** Let $m_0 = |\Omega_0|$ index the untreated cells, let $P_0 = \mathrm{diag}(p_c : (c,t) \in \Omega_0) \in \mathbb{R}^{m_0 \times m_0}$, and let $A_{\text{eq}} \in \mathbb{R}^{((C+1)+(T-1)) \times m_0}$ be the full-row-rank matrix encoding the cohort and time FE invariance equations on $\Omega_0$ (dropping the redundant $t = 0$ time equation). Any admissible weight perturbation $W = W^{\text{BJS}} + \Delta W \in \mathcal{W}(\mathcal{P})$ has $\Delta W = 0$ on $\Omega_1$ and $A_{\text{eq}}\,\Delta w_0 = 0$ on $\Omega_0$. Let $E_0 \in \mathbb{R}^{m_0 \times CT}$ map the treated-cohort violation vector $x = (\delta_{c,t})_{c \ge 1, t} \in \mathbb{R}^{CT}$ onto its restriction to untreated cells $\Omega_0$ (with zeros on cohort $0$). Then
$$Q_{\Omega_0} := P_0 - P_0 A_{\text{eq}}^\top \big(A_{\text{eq}} P_0 A_{\text{eq}}^\top\big)^{-1} A_{\text{eq}} P_0 \succeq 0, \qquad Q := E_0^\top Q_{\Omega_0} E_0 \succeq 0.$$
Equivalently, $Q_{\Omega_0} = P_0^{1/2}(I - \Pi)P_0^{1/2}$ where $\Pi$ is the orthogonal projection onto $\mathrm{row}(A_{\text{eq}} P_0^{1/2})$, so $Q$ is symmetric positive semidefinite and for any $d_0 = E_0 x$, $\min_{A_{\text{eq}} z = 0} \left(\frac{1}{2} z^\top P_0^{-1} z - d_0^\top z\right) = -\frac{1}{2} x^\top Q x$.

*Proof.* Let $g(W, \delta) := \langle W, \delta \rangle^2 + \sigma^2 \|W\|_{P^{-1}}^2$ and $B(W) := \max_{\delta \in \Delta} \langle W, \delta \rangle$.
1. **Weak duality:** For every $\tilde{W} \in \mathcal{W}(\mathcal{P})$ and $\tilde{\delta} \in \Delta(\varepsilon, M)$, $\min_{W \in \mathcal{W}} g(W, \tilde{\delta}) \le g(\tilde{W}, \tilde{\delta}) \le \max_{\delta \in \Delta} g(\tilde{W}, \delta)$, hence
   $$\max_{\delta \in \Delta} \min_{W \in \mathcal{W}} g(W, \delta) \le \min_{W \in \mathcal{W}} \max_{\delta \in \Delta} g(W, \delta) = V^*.$$
2. **Existence & uniqueness of $W^*$:** Since $F(W) = B(W)^2 + \sigma^2 \|W\|_{P^{-1}}^2$ is continuous, strictly convex ($\sigma > 0$), and coercive on the nonempty closed affine subspace $\mathcal{W}(\mathcal{P})$, it attains a unique global minimizer $W^*$.
3. **Saddle-point equality:** Because $\Delta$ is compact and convex, the maximizing face $\mathcal{F}(W^*) = \{\delta \in \Delta : \langle W^*, \delta \rangle = B(W^*)\}$ is convex, so by Danskin's theorem $\partial(B^2)(W^*) = \{2 B(W^*) \delta : \delta \in \mathcal{F}(W^*)\}$. First-order optimality of $W^*$ on $\mathcal{W}(\mathcal{P})$ yields $\delta^* \in \mathcal{F}(W^*)$ such that $2 B(W^*) \delta^* + 2\sigma^2 P^{-1} W^* \in -N_{\mathcal{W}}(W^*)$, which is identically the first-order optimality condition for $W^*$ to minimize the strictly convex quadratic $W \mapsto g(W, \delta^*)$ over $\mathcal{W}(\mathcal{P})$. Therefore
   $$V^* = g(W^*, \delta^*) = \min_{W \in \mathcal{W}} g(W, \delta^*) \le \max_{\delta \in \Delta} \min_{W \in \mathcal{W}} g(W, \delta) \le V^*,$$
   establishing exact equality.
4. **Schur-complement identity:** Writing $W = W^{\text{BJS}} + \Delta W$ (orthogonal in the $P^{-1}$ inner product since $W^{\text{BJS}}$ minimizes $\|W\|_{P^{-1}}^2$ over $\mathcal{W}(\mathcal{P})$), minimizing $(\langle W^{\text{BJS}}, \delta \rangle + d_0^\top \Delta w_0)^2 + \sigma^2 \Delta w_0^\top P_0^{-1} \Delta w_0$ over $A_{\text{eq}} \Delta w_0 = 0$ yields $\Delta w_0^* = -\frac{\langle W^{\text{BJS}}, \delta \rangle}{\sigma^2 + \delta^\top Q \delta} Q_{\Omega_0} d_0$ and value $\sigma^2\,\mathrm{Var}(W^{\text{BJS}}) + \frac{\sigma^2 \langle W^{\text{BJS}}, \delta \rangle^2}{\sigma^2 + \delta^\top Q \delta}$. $\blacksquare$

Using Theorem 3 with exact-master Simplicial Decomposition, tight HiGHS dual-simplex tolerances (`1e-10`), and a certified dual residual bound on `mse_upper`, [`oracle.py`](oracle.py) and [`verify.py`](verify.py) certify **strict one-sided global optimality** `0 <= mse_upper - mse_lower < 1e-8` across every showcase panel (`+1.39e-15`, `+1.43e-15`, `+3.69e-14`) and all **52 plotted points** (including the 9 canonical grid nodes) of the 3-regime RMSE frontier (`[+3.14e-15, +1.88e-14]`).

---

## 5. Certified Showcase Panels ($\min_c p_c \ge 0.05$) & 3-Regime RMSE Frontier

> **Certification & Modeling Transparency:**
> - **Exact-rational vs. Float-certified values:** In every table below, all biases, variances, and adversary point estimates for **`CS-NT`, `CS-NYT`, `BJS`, and `Minimax-Bias`** are **exact-rationally certified** in `fractions.Fraction`. All values for **`Minimax-MSE`** are **float64 saddle-point certified** (`0 <= mse_upper - mse_lower < 1e-8` via Theorem 3; admissibility `< 1e-11`).
> - **Selection & Error-Structure Caveats:** Showcase Panels (a)–(c) are search-selected examples satisfying $\min_c p_c \ge 0.05$ to illustrate distinct regimes. All RMSE rankings assume homoskedastic, serially uncorrelated (i.i.d.) sampling errors across periods; positive serial correlation reduces `BJS`'s variance advantage over `CS-NT`.

### Panel (a): `CS-NT` Loses Sharply to `BJS` ($2.28\times$ Higher RMSE)
- **Panel:** $T = 14$, $g = (6, 9, 12)$, $p = (\frac{1}{20}, \frac{1}{2}, \frac{1}{4}, \frac{1}{5})$, $\varepsilon = \frac{1}{50}$, $M = \frac{1}{100}$, $\sigma = 0.35$.
- **Exact-Rational Estimators (`fractions.Fraction`):**
  - `CS-NT`: Bias $= \frac{1217}{5650} \approx 0.2154$, Var $= \frac{178800}{12769} \approx 14.003$, SD $= 1.3097$, **RMSE $= 1.3273$**.
  - `CS-NYT`: Bias $= \frac{251}{1130} \approx 0.2221$, Var $= \frac{65200}{12769} \approx 5.106$, SD $= 0.7909$, **RMSE $= 0.8215$**.
  - `BJS`: Bias $= \frac{19346}{76275} \approx 0.2536$, Var $= \frac{257600}{114921} \approx 2.242$, SD $= 0.5240$, **RMSE $= 0.5822$**.
  - `Minimax-Bias`: Bias $= \frac{1391}{11300} \approx 0.1231$, Var $= \frac{7520400}{12769} \approx 588.958$, SD $= 8.4940$, **RMSE $= 8.4948$**.
- **Float64 Saddle-Point Certified Estimator:**
  - `Minimax-MSE`: Bias $= 0.2508$, Var $= 2.247$, SD $= 0.5247$, **RMSE $= 0.5816$** (one-sided gap $+1.39 \times 10^{-15}$).
- **Takeaway:** Relying exclusively on the $5\%$ never-treated cohort inflates `CS-NT` variance by $6.25\times$ relative to `BJS` (under i.i.d. errors), yielding **$2.280\times$ higher worst-case RMSE**.

### Panel (b): `BJS` Loses Sharply to `CS-NT` ($2.11\times$ Higher RMSE; $3.79\times$ Worse Than `Minimax-MSE`)
- **Panel:** $T = 10$, $g = (8, 9)$, $p = (\frac{2}{5}, \frac{3}{10}, \frac{3}{10})$, $\varepsilon = \frac{1}{4}$, $M = \frac{1}{50}$, $\sigma = 0.04$.
- **Exact-Rational Estimators (`fractions.Fraction`):**
  - `CS-NT`: Bias $= \frac{73}{350} \approx 0.2086$, Var $= \frac{140}{27} \approx 5.185$, SD $= 0.0911$, **RMSE $= 0.2276$**.
  - `CS-NYT`: Bias $= \frac{93}{490} \approx 0.1898$, Var $= \frac{995}{189} \approx 5.265$, SD $= 0.0918$, **RMSE $= 0.2108$**.
  - `BJS`: Bias $= \frac{1993}{4200} \approx 0.4745$, Var $= \frac{4750}{1701} \approx 2.792$, SD $= 0.0668$, **RMSE $= 0.4792$**.
  - `Minimax-Bias`: Bias $= \frac{1}{30} \approx 0.0333$, Var $= \frac{215}{9} \approx 23.889$, SD $= 0.1955$, **RMSE $= 0.1983$**.
- **Float64 Saddle-Point Certified Estimator:**
  - `Minimax-MSE`: Bias $= 0.0681$, Var $= 7.098$, SD $= 0.1066$, **RMSE $= 0.1264$** (one-sided gap $+1.43 \times 10^{-15}$).
- **Takeaway:** With long pre-periods ($8$–$9$ periods) and short post-horizons ($1$–$2$ periods), BJS's averaging over distant pre-periods more than doubles worst-case bias (`0.4745` vs `0.2086`), giving **`BJS` $2.106\times$ higher RMSE than `CS-NT`** and **$3.790\times$ higher RMSE than `Minimax-MSE`**.

### Panel (c): Bounded Pre-Trend ($|\delta_{\text{pre}}| \le 0.05$) with Compounding Post-Treatment Drift
- **Panel:** $T = 14$, $g = (2, 5, 8)$, $p = (\frac{1}{5}, \frac{2}{5}, \frac{1}{5}, \frac{1}{5})$, $\varepsilon = \frac{1}{20} = 0.05$, $M = \frac{3}{100} = 0.03$, $\sigma = 0.05$, true overall $\mathrm{ATT} = +1$.
- **Important Caveat on Post-Treatment Drift & Variance:** Although pre-treatment violations stay inside $|\delta_{c,t}| \le 0.05$, Cohort 1 has only 2 pre-periods and 12 post-periods, so $|\Delta^2 \delta| \le 0.03$ compounds quadratically to a post-period peak of $\delta_{1, 13} = -3.59$ ($72\times \varepsilon$), producing an irreducible curvature floor of $B_{\min}(M) = 0.73$ alone.
- **Exact-Rational Expected Estimates under $-\delta^*_{\text{BJS}} \in \Delta(\frac{1}{20}, \frac{3}{100})$ (`fractions.Fraction`):**
  - `BJS`: Exact expected estimate $= -\frac{27893}{93600} \approx -0.2980$ (SD $= 0.0651$), WC-RMSE $= 1.2996$.
  - `CS-NYT`: Exact expected estimate $= -\frac{704}{2925} \approx -0.2407$ (SD $= 0.0893$), WC-RMSE $= 1.2439$.
  - `CS-NT`: Exact expected estimate $= -\frac{37}{156} \approx -0.2372$ (SD $= 0.0993$), WC-RMSE $= 1.2412$.
  - `Minimax-Bias`: Exact expected estimate $= +\frac{27}{100} = +0.2700$ (SD $= 0.8948$), WC-RMSE $= 1.1548$.
- **Float64 Saddle-Point Certified Estimator:**
  - `Minimax-MSE`: Expected estimate $= +0.1571$ (positive **in expectation**, with large sampling **$\mathrm{SD} = 0.5398$** due to extrapolation variance), WC-RMSE $= 1.0293$ (one-sided gap $+3.69 \times 10^{-14}$; $20.8\%$ lower WC-RMSE than `BJS`).

### Certified 3-Regime Worst-Case RMSE Frontier (`T=12, g=(4,7,10), p=(0.15,0.35,0.25,0.25), eps=0.05, M=0.02`)

Fixed-estimator exact-rational baselines (`fractions.Fraction`): `CS-NT` Bias $= \frac{1947}{4550}$ (`0.4279`), Var $= \frac{43200}{8281}$ (`5.2168`); `CS-NYT` Bias $= \frac{3979}{9100}$ (`0.4373`), Var $= \frac{1103875}{322959}$ (`3.4180`); `BJS` Bias $= \frac{82653}{165620}$ (`0.4991`), Var $= \frac{1134400}{753571}$ (`1.5054`); `Minimax-Bias` Bias $= \frac{207}{910}$ (`0.2275`), Var $= \frac{1689600}{8281}$ (`204.0333`). Exact standard-estimator crossovers occur at $\sigma = 0.0670$ (`CS-NT` $\to$ `CS-NYT`) and $\sigma = 0.1739$ (`CS-NYT` $\to$ `BJS`). Every `Minimax-MSE` point below is float64 saddle-point certified to `0 <= mse_upper - mse_lower < 1e-8`:

| $\sigma$ | `CS-NT` RMSE | `CS-NYT` RMSE | `BJS` RMSE | `Minimax-MSE` RMSE | One-Sided Gap | Best Standard | `Minimax-MSE` Savings |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0.01` | `0.4285` | `0.4376` | `0.4992` | **`0.2638`** | `+1.88e-14` | `CS-NT` | **38.4%** |
| `0.02` | `0.4303` | `0.4388` | `0.4997` | **`0.3004`** | `+5.25e-15` | `CS-NT` | **30.2%** |
| `0.05` | `0.4429` | `0.4469` | `0.5028` | **`0.3827`** | `+5.27e-15` | `CS-NT` | **13.6%** |
| `0.08` | `0.4653` | `0.4616` | `0.5086` | **`0.4269`** | `+3.91e-15` | `CS-NYT` | **7.5%** |
| `0.12` | `0.5082` | `0.4903` | `0.5203` | **`0.4647`** | `+9.60e-15` | `CS-NYT` | **5.2%** |
| `0.18` | `0.5934` | `0.5495` | `0.5457` | **`0.5116`** | `+5.55e-15` | `BJS` | **6.3%** |
| `0.25` | `0.7136` | `0.6363` | `0.5858` | **`0.5663`** | `+6.88e-15` | `BJS` | **3.3%** |
| `0.35` | `0.9067` | `0.7810` | `0.6584` | **`0.6490`** | `+1.01e-14` | `BJS` | **1.4%** |
| `0.50` | `1.2195` | `1.0226` | `0.7908` | **`0.7869`** | `+5.33e-15` | `BJS` | **0.5%** |

At $\sigma \ge 0.18$ (under i.i.d. errors), `BJS` approaches `Minimax-MSE` within **$0.5\%$–$6.3\%$** (`6.26%` at $\sigma = 0.18$, `0.50%` at $\sigma = 0.50$).
