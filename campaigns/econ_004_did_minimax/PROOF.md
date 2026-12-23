# Campaign ECON-004: Mathematical Proofs & Exact-Rational Certificates (`PROOF.md`)

**Campaign:** `econ_004_did_minimax` — Modern Staggered-DiD Worst-Case Bias & Minimax-MSE Showdown  
**Primary Conjecture Verdict:** **DISPROVED IN GENERAL** (exact-rational counterexamples certified for $C \ge 3$ treated cohorts at both $M = 0$ and strictly positive $M > 0$); **PROVED UNCONDITIONALLY** for $C = 1$ and for all estimators with non-positive pre-treatment weights on treated cohorts.

---

## 1. Exact Duality & Closed-Form Minimax-Bias Characterization

Let $\mathcal{P} = (T, g, p)$ be a balanced staggered-adoption panel as defined in [`SPEC.md`](SPEC.md), with $t \in \{0, \dots, T-1\}$, $2 \le g_1 < \dots < g_C \le T - 1$, $p_c > 0$, $\sum_{c=0}^C p_c = 1$, and overall post-treatment ATT target weights $v_{c,t} = p_c / S_1$ on $\Omega_1$.

### Lemma 1 (Compactness & Per-Cohort Dual Decomposition)
For any admissible estimator $W \in \mathcal{W}(\mathcal{P})$ and $\varepsilon \ge 0, M \ge 0$:
1. Because $g_c \ge 2$ for every treated cohort $c \in \{1, \dots, C\}$, both $t = 0$ and $t = 1$ lie in the pre-treatment window $\{0, \dots, g_c - 1\}$. Hence $|\delta_{c,0}| \le \varepsilon$ and $|\delta_{c,1}| \le \varepsilon$ bound the initial slope $|\delta_{c,1} - \delta_{c,0}| \le 2\varepsilon$, and $|\Delta^2 \delta_{c,t}| \le M$ bounds every subsequent $\delta_{c,t}$. Therefore $\Delta(\varepsilon, M) = \{0\}^T \times \prod_{c=1}^C \Delta_c(\varepsilon, M)$ is nonempty, compact, convex, and centrally symmetric.
2. Since $\delta_{0,t} \equiv 0$ and the constraints decouple across cohorts $c = 1, \dots, C$:
   $$\mathrm{WorstCaseBias}(W; \varepsilon, M) = \sum_{c=1}^C \max_{\delta_c \in \Delta_c(\varepsilon, M)} w_c^\top \delta_c = \sum_{c=1}^C \min_{u_c \in \mathbb{R}^{g_c},\; q_c \in \mathbb{R}^{T-2}} \Big(\varepsilon \|u_c\|_1 + M \|q_c\|_1\Big) \quad \text{s.t.} \quad P_c^\top u_c + D_2^\top q_c = w_c,$$
   where $P_c \in \mathbb{R}^{g_c \times T}$ selects pre-periods $0, \dots, g_c - 1$ and $(D_2 x)_k = x_{k+2} - 2x_{k+1} + x_k$ ($k = 0, \dots, T - 3$).

*Proof.* Standard LP strong duality holds because $\Delta_c(\varepsilon, M)$ is nonempty and compact. Weak duality follows immediately from Hölder's inequality: for any $(u_c, q_c)$ with $P_c^\top u_c + D_2^\top q_c = w_c$ and any $\delta_c \in \Delta_c(\varepsilon, M)$,
$$w_c^\top \delta_c = u_c^\top (P_c \delta_c) + q_c^\top (D_2 \delta_c) \le \varepsilon \|u_c\|_1 + M \|q_c\|_1.$$
Since the primal LP is feasible and bounded, strong duality attains equality. $\blacksquare$

### Proposition 1 (Irreducible Curvature Floor & Unique Closed-Form Minimax-Bias Estimator)
For every admissible $W \in \mathcal{W}(\mathcal{P})$ and every dual-feasible $(u_c, q_c)$:
1. Because $(P_c^\top u_c)_t = 0$ and $w_{c,t} = v_{c,t}$ for all $t \ge g_c$, backward substitution from $t = T - 1$ down to $t = g_c$ uniquely determines the post-treatment dual multipliers:
   $$q^*_{c, k} := \sum_{t = k + 2}^{T - 1} (t - k - 1)\, v_{c, t} > 0 \qquad \forall k \in \{g_c - 2, \dots, T - 3\}.$$
2. Consequently, every admissible estimator satisfies the universal lower bound:
   $$\mathrm{WorstCaseBias}(W; \varepsilon, M) \ge B_{\min}(M) := M \sum_{c=1}^C \sum_{k = g_c - 2}^{T - 3} q^*_{c,k} = M \sum_{c=1}^C \sum_{t = g_c}^{T - 1} \frac{(t - g_c + 1)(t - g_c + 2)}{2}\, v_{c,t}.$$
3. Setting $q_{c, k} = 0$ for $k < g_c - 2$, $q_{c, k} = q^*_{c, k}$ for $k \ge g_c - 2$, $u_c = 0$, $W^{\mathrm{MM\text{-}Bias}}_{c,\cdot} = D_2^\top q^*_c$ for $c \ge 1$, and $W^{\mathrm{MM\text{-}Bias}}_{0,t} = -\sum_{c=1}^C W^{\mathrm{MM\text{-}Bias}}_{c,t}$ yields an admissible estimator achieving $\mathrm{WorstCaseBias}(W^{\mathrm{MM\text{-}Bias}}; \varepsilon, M) = B_{\min}(M)$ **identically, independent of $\varepsilon \ge 0$**. Moreover, for $\varepsilon > 0, M > 0$, this estimator is **unique**.

*Proof.* Since $D_2 \mathbf{1} = 0$, $\sum_{t=0}^{T-1} (D_2^\top q^*_c)_t = 0$, and $(D_2^\top q^*_c)_t = v_{c,t}$ for $t \ge g_c$ by construction. Setting $W_{0,t} = -\sum_{c=1}^C W_{c,t}$ automatically enforces both time FE invariance and cohort-$0$ FE invariance ($\sum_t W_{0,t} = -\sum_{c=1}^C \sum_t W_{c,t} = 0$). Equality in $\varepsilon \|u_c\|_1 + M \sum_{k < g_c - 2} |q_{c,k}| + B_{\min}(M) \ge B_{\min}(M)$ holds iff $u_c = 0$ and $q_{c,k} = 0$ for all $k < g_c - 2$, proving uniqueness for $\varepsilon, M > 0$. $\blacksquare$

*Corollary (Zero-Pre-Trend Collapse):* When $\varepsilon = 0$, every admissible estimator $W \in \mathcal{W}(\mathcal{P})$ — including `CS-NT`, `CS-NYT`, `BJS`, and `Minimax-Bias` — attains the exact same worst-case bias $B_{\min}(M)$.

---

## 2. Theorem 1: Non-Positive Pre-Weight Dominance & Unconditional $C = 1$ Optimality of `CS-NT`

### Theorem 1 (Sign-Reversal Necessity & Single-Cohort Dominance)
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

Shifting a pre-period sequence upward by a constant $\kappa > 0$ preserves all second differences and the entering slope $\delta_{c, g_c - 1} - \delta_{c, g_c - 2}$. Explicitly, let
$$r^* \in \arg\min_{1 \le r \le g_c - 1} \left(\frac{2\varepsilon}{r} + \frac{r-1}{2} M\right), \qquad s^* := \frac{2\varepsilon}{r^*} + \frac{r^*-1}{2} M \ge 0.$$
Any feasible $\delta_c \in \Delta_c(\varepsilon, M)$ satisfies $\delta_{c, g_c - 1} - \delta_{c, g_c - 2} \le s^*$ (for if $s > s^*$, then $\delta_{c, g_c - 1 - r^*} \le \delta_{c, g_c - 1} - r^* s + \frac{r^*(r^*-1)}{2} M < \varepsilon - 2\varepsilon = -\varepsilon$, contradicting $|\delta_{c, g_c - 1 - r^*}| \le \varepsilon$). Conversely, define the explicit convex non-decreasing ramp
$$\delta^*_{c, g_c - 1 - j} := \begin{cases} \varepsilon - j s^* + \dfrac{j(j-1)}{2} M & \text{if } 0 \le j \le r^*, \\ -\varepsilon & \text{if } r^* < j \le g_c - 1. \end{cases}$$
Verify that $\delta^*_c$ attains $s^*$ and lies in $\Delta_c(\varepsilon, M)$:
1. $\delta^*_{c, g_c - 1} = +\varepsilon$, $\delta^*_{c, g_c - 1 - r^*} = -\varepsilon$, and for $1 \le j \le r^*$, the step $\delta^*_{c, g_c - 1 - j} - \delta^*_{c, g_c - j} = -s^* + (j-1)M \le -s^* + (r^*-1)M \le 0$ (where the last inequality follows from comparing $r^*$ with $r^*-1$ when $r^* \ge 2$, and holds trivially when $r^* = 1$). Hence $-\varepsilon \le \delta^*_{c,t} \le +\varepsilon = \delta^*_{c, g_c - 1}$ for **every** $t \in \{0, \dots, g_c - 1\}$, with $\delta^*_{c, g_c - 2} = \varepsilon - s^* < \varepsilon$ whenever $\varepsilon > 0$.
2. For $1 \le j \le r^* - 1$, $\Delta^2 \delta^* = +M$; for $j > r^*$, $\Delta^2 \delta^* = 0$; and at the kink $j = r^*$ (when $r^* < g_c - 1$), comparing $r^*$ against $r^* + 1 \le g_c - 1$ gives $\frac{2\varepsilon}{r^*} \le \frac{r^* + 1}{2} M$, so $\Delta^2 \delta^* = s^* - (r^* - 1) M = \frac{2\varepsilon}{r^*} - \frac{r^* - 1}{2} M \in [0, M]$.
3. Extending post-treatment via $\Delta^2 \delta^*_{c,t} = +M$ for all $t \ge g_c - 1$ yields a feasible witness $\delta^* \in \Delta(\varepsilon, M)$ attaining $\mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M)$.

Now evaluate **any** admissible $W$ with $W_{c,t} \le 0$ ($t < g_c$) on this exact same feasible witness $\delta^* \in \Delta(\varepsilon, M)$:
$$\sum_{t=0}^{g_c - 1} W_{c,t} \delta^*_{c,t} \ge \left(\sum_{t=0}^{g_c - 1} W_{c,t}\right) \delta^*_{c, g_c - 1} = -v_{c,\bullet}\,\delta^*_{c, g_c - 1} = \sum_{t=0}^{g_c - 1} W^{\text{CS-NT}}_{c,t} \delta^*_{c,t}.$$
Adding the identical post-treatment sum $\sum_{t \ge g_c} v_{c,t} \delta^*_{c,t}$ to both sides and summing over $c = 1, \dots, C$ yields:
$$\mathrm{WorstCaseBias}(W; \varepsilon, M) \ge \mathrm{Bias}(W; \delta^*) \ge \mathrm{Bias}(\text{CS-NT}; \delta^*) = \mathrm{WorstCaseBias}(\text{CS-NT}; \varepsilon, M).$$
For $C = 1$ with $\varepsilon > 0$, $W^{\text{BJS}}_{1, g_1 - 2} = -v_{1,\bullet}/g_1 < 0$ and $\delta^*_{1, g_1 - 2} < \delta^*_{1, g_1 - 1}$, making the inequality strict. $\blacksquare$

### Economic & Geometric Interpretation
Theorem 1 reveals a sharp structural requirement: **no estimator can beat `CS-NT` in worst-case bias without assigning strictly positive pre-treatment weights ($W_{c,t} > 0$) to at least one treated cohort $c \ge 1$ at some $t < g_c$.** Positive early pre-treatment weights combined with extra-negative late pre-treatment weights act as an *implicit linear-trend extrapolator* (like `Minimax-Bias`). Under staggered adoption ($C \ge 2$), **both `CS-NYT` and `BJS` naturally generate positive pre-treatment weights on later cohorts** because later cohorts serve as controls for earlier cohorts during intermediate periods $g_1 \le t < g_c$.

---

## 3. Theorem 2: Exact-Rational Disproof of `WorstCaseBias(CS-NT) <= WorstCaseBias(BJS)`

### Mechanism: Why `BJS` Beats `CS-NT` for $C \ge 3$ (and Why $C = 2$ Falls Short at $M = 0$)

At $M = 0$, every $\delta_c \in \Delta_c(\varepsilon, 0)$ is purely linear ($\delta_{c,t} = a_c + b_c t$ with $|b_c| \le \frac{2\varepsilon}{g_c - 1}$), so:
$$\mathrm{WorstCaseBias}(W; \varepsilon, 0) = \sum_{c=1}^C \frac{2\varepsilon}{g_c - 1} \left|\sum_{t=0}^{T-1} W_{c,t}\, t\right|.$$

- **Why Cohort 1 always penalizes BJS by $+v_{1,\bullet}\varepsilon$:** Because periods $t \in \{0, \dots, g_1 - 1\}$ are symmetric in $\Omega_0$, BJS assigns uniform pre-weights $W^{\text{BJS}}_{1,t} = -v_{1,\bullet}/g_1$ on cohort $1$, shifting cohort $1$'s pre-treatment center of mass backward from $g_1 - 1$ to $(g_1 - 1)/2$. This adds exactly $\frac{2\varepsilon}{g_1 - 1} \cdot v_{1,\bullet}\frac{g_1 - 1}{2} = +v_{1,\bullet}\varepsilon$ to BJS's bias on cohort $1$ (independent of $g_1$ and $T$).
- **Why $C = 2$ falls short at $M = 0$ ($p_0 \to 0$ limit):** With only two treated cohorts ($g_1 < g_2$), cohort $2$ absorbs $-v_1$ at each of the $K = g_2 - g_1$ intermediate periods $t \in \{g_1, \dots, g_2 - 1\}$ and receives positive weights on $t < g_1$. Its maximum possible linear-trend gain over `CS-NT` is bounded by $\frac{(g_2 - g_1) g_2}{g_2 - 1} v_1 \varepsilon$, which satisfies:
  $$\frac{(g_2 - g_1) g_2}{g_2 - 1} \le \frac{(T - 1 - g_1)(T - 1)}{T - 2} = (T - g_1) - \frac{g_1 - 1}{T - 2} < T - g_1 = \frac{v_{1,\bullet}}{v_1}.$$
  Thus on $C = 2$, cohort $2$'s gain never overtakes cohort $1$'s $+v_{1,\bullet}\varepsilon$ loss. (By contrast, `CS-NYT` leaves cohort $1$ **untouched** — paying **zero** loss on cohort $1$ — while placing positive pre-weights on cohort $2$, so `CS-NYT` beats `CS-NT` immediately at $C = 2, T = 4$!)
- **Why $C \ge 3$ breaks the conjecture for `BJS`:** With three or more staggered cohorts ($g_1 < g_2 < \dots < g_C$), **multiple** later cohorts $c = 2, \dots, C$ simultaneously absorb earlier cohorts' treatment weights during their late pre-periods and receive positive weights during their early pre-periods. Each later cohort $c \ge 2$ shifts its pre-treatment center of mass forward — even completely annihilating its linear-trend bias ($\sum_t W^{\text{BJS}}_{c,t} t \approx 0$). Because cohort $1$'s penalty stays capped at $+v_{1,\bullet}\varepsilon$ while the **cumulative** gain across cohorts $c = 2, \dots, C$ grows with the horizon $T$, the aggregate sum reverses sign: $\mathrm{WorstCaseBias}(\text{BJS}) < \mathrm{WorstCaseBias}(\text{CS-NT})$. By continuity of the optimal LP value in $M$, the strict inequality persists into an open neighborhood of strictly positive $M > 0$!

### Exact-Rational Counterexample Certificates (`fractions.Fraction`)

Every witness below is verified in **100% exact rational arithmetic** by [`verify.py`](verify.py) via [`oracle.py`](oracle.py): exact cohort FE invariance (`== Fraction(0)`), exact time FE invariance (`== Fraction(0)`), exact ATT weights (`== v_{c,t}`), exact primal feasibility of $\delta^* \in \Delta(\varepsilon, M)$, exact dual feasibility ($P_c^\top u_c + D_2^\top q_c = W_c$), and exact strong duality (`primal_obj == dual_obj` identically in `Fraction`).

| Witness | Panel $(T, g, p)$ | $(\varepsilon, M)$ | Exact `CS-NT` Bias | Exact `BJS` / `CS-NYT` Bias | Exact Difference | Strict `<` |
| :--- | :--- | :--- | :--- | :--- | :--- | :---: |
| **1A (Compact $C=3$, $M=0$)** | $T=80,\; g=(2,5,14)$, $p=(\frac{1}{10000},\frac{73}{100},\frac{27}{200},\frac{1349}{10000})$ | $(1,\; 0)$ | $\frac{51312319}{822991} \approx 62.348579$ | **BJS:** $\frac{1385275460}{22220757} \approx 62.341506$ | $-0.007072$ | **TRUE** |
| **1B (Compact $C=3$, $M>0$)** | Same as 1A | $(1,\; \frac{1}{2000})$ | $\frac{310440744721}{4937946000} \approx 62.868396$ | **BJS:** $\frac{209535882691}{3333113550} \approx 62.864910$ | $-0.003486$ | **TRUE** |
| **2A (Clean % $C=3$, $M=0$)** | $T=200,\; g=(2,8,25)$, $p=(\frac{1}{100},\frac{39}{50},\frac{11}{100},\frac{1}{10})$ | $(1,\; 0)$ | $\frac{167596}{1029} \approx 162.872692$ | **BJS:** $\frac{363109550}{2229843} \approx 162.840859$ | $-0.031833$ | **TRUE** |
| **2B (Clean % $C=3$, $M>0$)** | Same as 2A | $(1,\; \frac{1}{1000})$ | $\frac{8587722671}{50678250} \approx 169.455786$ | **BJS:** $\frac{3778471211}{22298430} \approx 169.450101$ | $-0.005685$ | **TRUE** |
| **3 (Minimal $C=2$, `CS-NYT`)** | $T=4,\; g=(2,3)$, $p=(\frac{1}{10},\frac{9}{20},\frac{9}{20})$ | $(1,\; 10)$ | $\frac{58}{3} \approx 19.333333$ | **CS-NYT:** $\frac{620}{33} \approx 18.787879$ | $-0.545455$ | **TRUE** |

*(Note: Exploratory search also verified that `WorstCaseBias(BJS) < WorstCaseBias(CS-NT)` persists even when all cohort shares satisfy $\min_c p_c \ge 0.05$, e.g. $T=300, g=(2,4,8,16,32,64), p_0=0.05$ and $T=400, g=(2,5,12,28,65), p_0=0.05$; however, for practical applied panels $T \le 25$ with $M/\varepsilon$ non-negligible, `CS-NT` almost always has strictly lower worst-case bias than `BJS`.)*

---

## 4. Theorem 3: Exact Saddle-Point Duality for Minimax-MSE

### Theorem 3 (Hardest 1D Subproblem Duality for Staggered-DiD Minimax-MSE)
For $\sigma > 0$ and compact centrally symmetric $\Delta(\varepsilon, M)$, the Minimax-MSE problem
$$V^* := \min_{W \in \mathcal{W}(\mathcal{P})} \left[\left(\max_{\delta \in \Delta(\varepsilon, M)} \langle W, \delta \rangle\right)^2 + \sigma^2 \sum_{c,t} \frac{W_{c,t}^2}{p_c}\right]$$
has a unique global minimizer $W^*$ and satisfies exact minimax saddle-point equality:
$$V^* = \max_{\delta \in \Delta(\varepsilon, M)} \min_{W \in \mathcal{W}(\mathcal{P})} \left[\langle W, \delta \rangle^2 + \sigma^2 \sum_{c,t} \frac{W_{c,t}^2}{p_c}\right] = \sigma^2\,\mathrm{Var}(W^{\text{BJS}}) + \max_{\delta \in \Delta(\varepsilon, M)} \frac{\sigma^2\,\langle W^{\text{BJS}}, \delta \rangle^2}{\sigma^2 + \delta^\top Q \delta},$$
where $Q \succeq 0$ is the Schur-complement covariance projection onto the nullspace of the FE constraints on $\Omega_0$.

*Proof.* Let $B(W) = \max_{\delta \in \Delta} \langle W, \delta \rangle$. Because $\Delta$ is compact and convex, the maximizing face $\mathcal{F}(W^*) = \{\delta \in \Delta : \langle W^*, \delta \rangle = B(W^*)\}$ is convex, so by Danskin's theorem $\partial(B^2)(W^*) = \{2 B(W^*) \delta : \delta \in \mathcal{F}(W^*)\}$. First-order optimality of $W^*$ for the strictly convex objective $F(W) = B(W)^2 + \sigma^2 \|W\|_{P^{-1}}^2$ over the affine space $\mathcal{W}(\mathcal{P})$ gives existence of $\delta^* \in \mathcal{F}(W^*)$ such that $2 B(W^*) \delta^* + 2\sigma^2 P^{-1} W^* \in -N_{\mathcal{W}}(W^*)$. This is identically the first-order optimality condition for $W^*$ to minimize $g_{\delta^*}(W) = \langle W, \delta^* \rangle^2 + \sigma^2 \|W\|_{P^{-1}}^2$ over $\mathcal{W}(\mathcal{P})$. Expanding $W = W^{\text{BJS}} + \Delta W$ (orthogonal in the $P^{-1}$ inner product since $W^{\text{BJS}}$ minimizes $\|W\|_{P^{-1}}^2$) yields the closed-form Schur-complement fractional value. $\blacksquare$

This theorem lets [`oracle.py`](oracle.py) certify **global Minimax-MSE optimality** independently via `MSE_upper(W*) - MSE_lower(delta*) < 1e-8` (attaining `3.1e-14`, `3.6e-11`, and `1.1e-9` across Showcases (a), (b), and (c)).

---

## 5. Certified Applied-Realistic Showcase Panels ($\min_c p_c \ge 0.05$)

All exact biases, variances, and sign-flip estimates below are exact-rationally certified in [`verification.json`](verification.json).

### Panel (a): `CS-NT` Loses Sharply to `BJS` ($2.28\times$ Higher RMSE)
- **Panel:** $T = 14$, $g = (6, 9, 12)$, $p = (\frac{1}{20}, \frac{1}{2}, \frac{1}{4}, \frac{1}{5})$, $\varepsilon = \frac{1}{50}$, $M = \frac{1}{100}$, $\sigma = 0.35$.
- **Exact Results:**
  - `CS-NT`: Bias $= \frac{1217}{5650} \approx 0.2154$, Var $= \frac{178800}{12769} \approx 14.003$, **RMSE $= 1.3273$**.
  - `CS-NYT`: Bias $= \frac{251}{1130} \approx 0.2221$, Var $= \frac{65200}{12769} \approx 5.106$, **RMSE $= 0.8215$**.
  - `BJS`: Bias $= \frac{19346}{76275} \approx 0.2536$, Var $= \frac{257600}{114921} \approx 2.242$, **RMSE $= 0.5822$**.
  - `Minimax-MSE`: Bias $= 0.2508$, Var $= 2.247$, **RMSE $= 0.5816$** (saddle-point gap $3.09 \times 10^{-14}$).
- **Headline:** `CS-NT` has **$2.280\times$ higher worst-case RMSE** than `BJS` because discarding early pre-periods and relying solely on the 5% never-treated group inflates variance by $6.25\times$.

### Panel (b): `BJS` Loses Sharply to `CS-NT` ($2.11\times$ Higher RMSE; $3.79\times$ Worse Than `Minimax-MSE`)
- **Panel:** $T = 10$, $g = (8, 9)$, $p = (\frac{2}{5}, \frac{3}{10}, \frac{3}{10})$, $\varepsilon = \frac{1}{4}$, $M = \frac{1}{50}$, $\sigma = 0.04$.
- **Exact Results:**
  - `CS-NT`: Bias $= \frac{73}{350} \approx 0.2086$, Var $= \frac{140}{27} \approx 5.185$, **RMSE $= 0.2276$**.
  - `CS-NYT`: Bias $= \frac{93}{490} \approx 0.1898$, Var $= \frac{995}{189} \approx 5.265$, **RMSE $= 0.2108$**.
  - `BJS`: Bias $= \frac{1993}{4200} \approx 0.4745$, Var $= \frac{4750}{1701} \approx 2.792$, **RMSE $= 0.4792$**.
  - `Minimax-MSE`: Bias $= 0.0681$, Var $= 7.098$, **RMSE $= 0.1264$** (saddle-point gap $-3.61 \times 10^{-11}$).
- **Headline:** With long pre-periods ($8$–$9$ periods) and short post-horizons ($1$–$2$ periods), BJS's equal averaging over all pre-periods more than doubles worst-case bias (`0.4745` vs `0.2086`), giving **`BJS` $2.106\times$ higher RMSE than `CS-NT`** and **$3.790\times$ higher RMSE than `Minimax-MSE`**.

### Panel (c): Visually Flat Pre-Trend ($|\delta_{c,t}| \le 0.05$) Flips the Sign of All Standard Modern DiD Estimators
- **Panel:** $T = 14$, $g = (2, 5, 8)$, $p = (\frac{1}{5}, \frac{2}{5}, \frac{1}{5}, \frac{1}{5})$, $\varepsilon = \frac{1}{20} = 0.05$, $M = \frac{3}{100} = 0.03$, $\sigma = 0.05$, true overall $\mathrm{ATT} = +1$.
- **Exact Results under the single exact-rational adversary $-\delta^*_{\text{BJS}} \in \Delta(\frac{1}{20}, \frac{3}{100})$:**
  - `BJS`: **Exact Estimate $= -\frac{27893}{93600} \approx -0.2980$** (**SIGN FLIP!**), WC-RMSE $= 1.2996$.
  - `CS-NYT`: **Exact Estimate $= -\frac{704}{2925} \approx -0.2407$** (**SIGN FLIP!**), WC-RMSE $= 1.2439$.
  - `CS-NT`: **Exact Estimate $= -\frac{37}{156} \approx -0.2372$** (**SIGN FLIP!**), WC-RMSE $= 1.2412$.
  - `Minimax-MSE`: **Estimate $= +0.1571$** (**SIGN PRESERVED!**), WC-RMSE $= 1.0293$ (saddle-point gap $-1.11 \times 10^{-9}$, $20.8\%$ lower WC-RMSE than BJS).
  - `Minimax-Bias`: **Exact Estimate $= +\frac{27}{100} = +0.2700$**, WC-RMSE $= 1.1548$.
