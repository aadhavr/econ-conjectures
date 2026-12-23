import EconConjectures.DiD.Defs

/-!
# Campaign ECON-004: General Symbolic Theorems (`Theorems.lean`)

Complete, sorry-free formalization (using only standard Lean axioms) of:
- **Lemma 1:** Per-cohort and full-panel weak LP duality upper bounds & compactness (`BddAbove`).
- **Proposition 1:** Universal curvature floor `B_min(M)`, closed-form `Minimax-Bias` attaining
  `B_min(M)` identically for all `ε ≥ 0`, and zero-pre-trend collapse (`ε = 0`).
- **Theorem 1:** Non-positive pre-weight dominance of `CS-NT` over every admissible estimator
  with `W_{c,t} ≤ 0` on pre-periods, plus strict `WorstCaseBias(CS-NT) < WorstCaseBias(BJS)`
  for all single-treated-cohort panels (`C = 1`, `ε > 0`).
- **Exact Canonical-Dual Formula:** General symbolic closed-form worst-case bias theorem used
  to certify Witnesses 1A and 1B without matrix inversion or `native_decide`.
-/

open scoped BigOperators

namespace EconConjectures.DiD

noncomputable section

/-! ### Part 1: Backward Double-Sum Identity & Lemma 1 (Weak LP Duality + `BddAbove`) -/

/-- Backward double sum `(backwardDoubleSum T w)_k = ∑_{t ≥ k+2} (t - k - 1) w_t`. -/
def backwardDoubleSum (T : ℕ) (w : Fin T → ℝ) (k : Fin (T - 2)) : ℝ :=
  ∑ t : Fin T, if k.val + 2 ≤ t.val then ((t.val - k.val - 1 : ℕ) : ℝ) * w t else 0

/-- Exact algebraic inverse of `D₂ᵀ` on coordinates `t ≥ 2`:
`(D₂ᵀ (backwardDoubleSum T w))_t = w_t` for every `t ≥ 2`. -/
lemma d2Transpose_backwardDoubleSum_ge_two {T : ℕ} (w : Fin T → ℝ) (t : Fin T) (ht : 2 ≤ t.val) :
    d2Transpose T (backwardDoubleSum T w) t = w t := by
  unfold d2Transpose backwardDoubleSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ s : Fin T,
      ∑ k : Fin (T - 2),
        (if k.val + 2 ≤ s.val then ((s.val - k.val - 1 : ℕ) : ℝ) * w s else 0) *
          d2Coeff k.val t.val =
      if s = t then w t else 0 := by
    intro s
    -- Each k contributes only when k ∈ {t-2, t-1, t}
    have hcoeff : ∀ k : Fin (T - 2),
        (if k.val + 2 ≤ s.val then ((s.val - k.val - 1 : ℕ) : ℝ) * w s else 0) *
          d2Coeff k.val t.val =
        ((if k.val + 2 = t.val ∧ k.val + 2 ≤ s.val then ((s.val - k.val - 1 : ℕ) : ℝ) * w s else 0) +
         (if k.val + 1 = t.val ∧ k.val + 2 ≤ s.val then (-2 : ℝ) * (((s.val - k.val - 1 : ℕ) : ℝ) * w s) else 0) +
         (if k.val = t.val ∧ k.val + 2 ≤ s.val then ((s.val - k.val - 1 : ℕ) : ℝ) * w s else 0)) := by
      intro k
      unfold d2Coeff
      by_cases h1 : t.val = k.val + 2 <;> by_cases h2 : t.val = k.val + 1 <;>
        by_cases h3 : t.val = k.val <;> by_cases hs : k.val + 2 ≤ s.val
      all_goals
        first
        | omega
        | (simp [h1, h2, h3, hs, eq_comm]; try ring)
    simp_rw [hcoeff, Finset.sum_add_distrib]
    have ht2 : t.val - 2 < T - 2 := by omega
    have hsum1 :
        ∑ k : Fin (T - 2),
          (if k.val + 2 = t.val ∧ k.val + 2 ≤ s.val then ((s.val - k.val - 1 : ℕ) : ℝ) * w s else 0) =
        if t.val ≤ s.val then ((s.val - t.val + 1 : ℕ) : ℝ) * w s else 0 := by
      have hrew : ∀ k : Fin (T - 2),
          (if k.val + 2 = t.val ∧ k.val + 2 ≤ s.val then ((s.val - k.val - 1 : ℕ) : ℝ) * w s else 0) =
          (if k = ⟨t.val - 2, ht2⟩ then (if t.val ≤ s.val then ((s.val - t.val + 1 : ℕ) : ℝ) * w s else 0) else 0) := by
        intro k
        by_cases hk : k = ⟨t.val - 2, ht2⟩
        · subst hk
          have hkv : t.val - 2 + 2 = t.val := by omega
          have hsub : t.val ≤ s.val → s.val - (t.val - 2) - 1 = s.val - t.val + 1 := by intro; omega
          by_cases hs : t.val ≤ s.val
          · simp [hkv, hs, hsub hs]
          · simp [hkv, hs]
        · have hne : k.val + 2 ≠ t.val := by
            intro h; exact hk (Fin.ext (show k.val = t.val - 2 by omega))
          simp [hk, hne]
      simp_rw [hrew]
      simp [Finset.sum_ite_eq']
    have hsum2 :
        ∑ k : Fin (T - 2),
          (if k.val + 1 = t.val ∧ k.val + 2 ≤ s.val then (-2 : ℝ) * (((s.val - k.val - 1 : ℕ) : ℝ) * w s) else 0) =
        if t.val + 1 ≤ s.val then (-2 : ℝ) * (((s.val - t.val : ℕ) : ℝ) * w s) else 0 := by
      by_cases ht1 : t.val - 1 < T - 2
      · have hrew : ∀ k : Fin (T - 2),
            (if k.val + 1 = t.val ∧ k.val + 2 ≤ s.val then (-2 : ℝ) * (((s.val - k.val - 1 : ℕ) : ℝ) * w s) else 0) =
            (if k = ⟨t.val - 1, ht1⟩ then (if t.val + 1 ≤ s.val then (-2 : ℝ) * (((s.val - t.val : ℕ) : ℝ) * w s) else 0) else 0) := by
          intro k
          by_cases hk : k = ⟨t.val - 1, ht1⟩
          · subst hk
            have hkv1 : t.val - 1 + 1 = t.val := by omega
            have hkv2 : t.val - 1 + 2 = t.val + 1 := by omega
            have hsub : t.val + 1 ≤ s.val → s.val - (t.val - 1) - 1 = s.val - t.val := by intro; omega
            by_cases hs : t.val + 1 ≤ s.val
            · simp [hkv1, hkv2, hs, hsub hs]
            · simp [hkv1, hkv2, hs]
          · have hne : k.val + 1 ≠ t.val := by
              intro h; exact hk (Fin.ext (show k.val = t.val - 1 by omega))
            simp [hk, hne]
        simp_rw [hrew]
        simp [Finset.sum_ite_eq']
      · have hns : ¬ t.val + 1 ≤ s.val := by omega
        have hzero : ∀ k : Fin (T - 2), ¬ (k.val + 1 = t.val ∧ k.val + 2 ≤ s.val) := by
          intro k ⟨h1, _⟩; omega
        simp [hns, hzero]
    have hsum3 :
        ∑ k : Fin (T - 2),
          (if k.val = t.val ∧ k.val + 2 ≤ s.val then ((s.val - k.val - 1 : ℕ) : ℝ) * w s else 0) =
        if t.val + 2 ≤ s.val then ((s.val - t.val - 1 : ℕ) : ℝ) * w s else 0 := by
      by_cases ht0 : t.val < T - 2
      · have hrew : ∀ k : Fin (T - 2),
            (if k.val = t.val ∧ k.val + 2 ≤ s.val then ((s.val - k.val - 1 : ℕ) : ℝ) * w s else 0) =
            (if k = ⟨t.val, ht0⟩ then (if t.val + 2 ≤ s.val then ((s.val - t.val - 1 : ℕ) : ℝ) * w s else 0) else 0) := by
          intro k
          by_cases hk : k = ⟨t.val, ht0⟩
          · subst hk; simp
          · have hne : k.val ≠ t.val := by intro h; exact hk (Fin.ext h)
            simp [hk, hne]
        simp_rw [hrew]
        simp [Finset.sum_ite_eq']
      · have hns : ¬ t.val + 2 ≤ s.val := by omega
        have hzero : ∀ k : Fin (T - 2), ¬ (k.val = t.val ∧ k.val + 2 ≤ s.val) := by
          intro k ⟨h1, _⟩; omega
        simp [hns, hzero]
    rw [hsum1, hsum2, hsum3]
    by_cases hlt : s.val < t.val
    · have hne : s ≠ t := by intro h; omega
      have h1 : ¬ t.val ≤ s.val := by omega
      have h2 : ¬ t.val + 1 ≤ s.val := by omega
      have h3 : ¬ t.val + 2 ≤ s.val := by omega
      simp [hne, h1, h2, h3]
    · by_cases heq : s.val = t.val
      · have hst : s = t := Fin.ext heq
        subst hst
        have h2 : ¬ s.val + 1 ≤ s.val := by omega
        have h3 : ¬ s.val + 2 ≤ s.val := by omega
        simp [h2, h3]
      · by_cases heq1 : s.val = t.val + 1
        · have hne : s ≠ t := by intro h; omega
          have h1 : t.val ≤ s.val := by omega
          have h2 : t.val + 1 ≤ s.val := by omega
          have h3 : ¬ t.val + 2 ≤ s.val := by omega
          have hb : s.val - t.val = 1 := by omega
          have ha : s.val - t.val + 1 = 2 := by omega
          simp only [hne, h1, h2, h3, ha, hb, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
          ring
        · have hne : s ≠ t := by intro h; omega
          have h1 : t.val ≤ s.val := by omega
          have h2 : t.val + 1 ≤ s.val := by omega
          have h3 : t.val + 2 ≤ s.val := by omega
          have ha : ((s.val - t.val + 1 : ℕ) : ℝ) = (s.val : ℝ) - (t.val : ℝ) + 1 := by
            have : s.val - t.val + 1 + t.val = s.val + 1 := by omega
            have hcast : ((s.val - t.val + 1 : ℕ) : ℝ) + (t.val : ℝ) = (s.val : ℝ) + 1 := by
              exact_mod_cast this
            linarith
          have hb : ((s.val - t.val : ℕ) : ℝ) = (s.val : ℝ) - (t.val : ℝ) := by
            have : s.val - t.val + t.val = s.val := by omega
            have hcast : ((s.val - t.val : ℕ) : ℝ) + (t.val : ℝ) = (s.val : ℝ) := by
              exact_mod_cast this
            linarith
          have hc : ((s.val - t.val - 1 : ℕ) : ℝ) = (s.val : ℝ) - (t.val : ℝ) - 1 := by
            have : s.val - t.val - 1 + t.val + 1 = s.val := by omega
            have hcast : ((s.val - t.val - 1 : ℕ) : ℝ) + (t.val : ℝ) + 1 = (s.val : ℝ) := by
              exact_mod_cast this
            linarith
          simp [hne, h1, h2, h3, ha, hb, hc]
          ring
  simp_rw [hterm]
  simp [Finset.sum_ite_eq']

/-- Zero-sum and zero-first-moment identity: if `∑ w_t = 0` and `∑ t * w_t = 0`,
then `D₂ᵀ (backwardDoubleSum T w) = w` on ALL coordinates `t : Fin T` (including `t = 0, 1`). -/
lemma d2Transpose_backwardDoubleSum_eq_all {T : ℕ} (hT : 3 ≤ T) (w : Fin T → ℝ)
    (hsum0 : ∑ t : Fin T, w t = 0)
    (hsum1 : ∑ t : Fin T, (t.val : ℝ) * w t = 0) :
    ∀ t : Fin T, d2Transpose T (backwardDoubleSum T w) t = w t := by
  have hge2 : ∀ t : Fin T, 2 ≤ t.val → d2Transpose T (backwardDoubleSum T w) t = w t :=
    fun t ht => d2Transpose_backwardDoubleSum_ge_two w t ht
  set r : Fin T → ℝ := fun t => d2Transpose T (backwardDoubleSum T w) t - w t
  have hr_ge2 : ∀ t : Fin T, 2 ≤ t.val → r t = 0 := by
    intro t ht; simp [r, hge2 t ht]
  have hr_sum0 : ∑ t : Fin T, r t = 0 := by
    simp only [r, Finset.sum_sub_distrib, sum_d2Transpose, hsum0, sub_self]
  have hr_sum1 : ∑ t : Fin T, (t.val : ℝ) * r t = 0 := by
    have hlin : ∑ t : Fin T, (t.val : ℝ) * d2Transpose T (backwardDoubleSum T w) t = 0 := by
      have hcomm : ∑ t : Fin T, (t.val : ℝ) * d2Transpose T (backwardDoubleSum T w) t =
          ∑ t : Fin T, d2Transpose T (backwardDoubleSum T w) t * (t.val : ℝ) :=
        Finset.sum_congr rfl (fun t _ => mul_comm _ _)
      rw [hcomm, sum_d2Transpose_mul]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hd2 : secondDiff T (fun t : Fin T => (t.val : ℝ)) k = 0 := by
        unfold secondDiff; simp; ring
      rw [hd2, mul_zero]
    have hrew : ∑ t : Fin T, (t.val : ℝ) * r t =
        (∑ t : Fin T, (t.val : ℝ) * d2Transpose T (backwardDoubleSum T w) t) -
        (∑ t : Fin T, (t.val : ℝ) * w t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun t _ => by simp [r]; ring)
    rw [hrew, hlin, hsum1, sub_self]
  have h0lt : 0 < T := by omega
  have h1lt : 1 < T := by omega
  have hsplit0 : ∑ t : Fin T, r t = r ⟨0, h0lt⟩ + r ⟨1, h1lt⟩ := by
    have hrew : ∀ t : Fin T, r t =
        (if t = ⟨0, h0lt⟩ then r ⟨0, h0lt⟩ else 0) +
        (if t = ⟨1, h1lt⟩ then r ⟨1, h1lt⟩ else 0) := by
      intro t
      by_cases h0 : t = ⟨0, h0lt⟩
      · subst h0; simp
      · by_cases h1 : t = ⟨1, h1lt⟩
        · subst h1; simp
        · have hge : 2 ≤ t.val := by
            have hn0 : t.val ≠ 0 := fun h => h0 (Fin.ext h)
            have hn1 : t.val ≠ 1 := fun h => h1 (Fin.ext h)
            omega
          simp [h0, h1, hr_ge2 t hge]
    rw [Finset.sum_congr rfl (fun t _ => hrew t), Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hsplit1 : ∑ t : Fin T, (t.val : ℝ) * r t = r ⟨1, h1lt⟩ := by
    have hrew : ∀ t : Fin T, (t.val : ℝ) * r t =
        if t = ⟨1, h1lt⟩ then r ⟨1, h1lt⟩ else 0 := by
      intro t
      by_cases h1 : t = ⟨1, h1lt⟩
      · subst h1; simp
      · by_cases h0 : t.val = 0
        · simp [h1, h0]
        · have hge : 2 ≤ t.val := by
            have hn1 : t.val ≠ 1 := fun h => h1 (Fin.ext h)
            omega
          simp [h1, hr_ge2 t hge]
    simp_rw [hrew]
    simp [Finset.sum_ite_eq']
  have hr1 : r ⟨1, h1lt⟩ = 0 := by linarith
  have hr0 : r ⟨0, h0lt⟩ = 0 := by linarith
  intro t
  have hrt : r t = 0 := by
    by_cases h0 : t = ⟨0, h0lt⟩
    · subst h0; exact hr0
    · by_cases h1 : t = ⟨1, h1lt⟩
      · subst h1; exact hr1
      · have hge : 2 ≤ t.val := by
          have hn0 : t.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hn1 : t.val ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        exact hr_ge2 t hge
  simp only [r] at hrt
  linarith

/-- **Lemma 1 (Per-Cohort Weak LP Duality):**
If `w_t = u_t + (D₂ᵀ q)_t` with `u` supported on pre-periods `t < g_c`, then for every
`δ ∈ Δ_c(ε, M)`, `|w · δ| ≤ ε ∑_{t < g_c} |u_t| + M ∑_k |q_k|`. -/
theorem lemma1_cohort_weak_duality {T g_c : ℕ} {eps M : ℝ}
    (w u : Fin T → ℝ) (q : Fin (T - 2) → ℝ)
    (hu_supp : ∀ t : Fin T, g_c ≤ t.val → u t = 0)
    (hdual : ∀ t : Fin T, w t = u t + d2Transpose T q t)
    {δ : Fin T → ℝ} (hδ : InDeltaCohort T g_c eps M δ) :
    |cohortBias T w δ| ≤
      eps * (∑ t : Fin T, |u t|) + M * (∑ k : Fin (T - 2), |q k|) := by
  have hdecomp : cohortBias T w δ =
      (∑ t : Fin T, u t * δ t) + (∑ k : Fin (T - 2), q k * secondDiff T δ k) := by
    unfold cohortBias
    have h1 : ∑ t : Fin T, w t * δ t =
        (∑ t : Fin T, u t * δ t) + (∑ t : Fin T, d2Transpose T q t * δ t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => by rw [hdual t]; ring)
    rw [h1, sum_d2Transpose_mul]
  rw [hdecomp]
  have htri := abs_add_le (∑ t : Fin T, u t * δ t) (∑ k : Fin (T - 2), q k * secondDiff T δ k)
  have hpre : |∑ t : Fin T, u t * δ t| ≤ eps * ∑ t : Fin T, |u t| := by
    calc |∑ t : Fin T, u t * δ t|
        ≤ ∑ t : Fin T, |u t * δ t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin T, eps * |u t| := by
          refine Finset.sum_le_sum (fun t _ => ?_)
          rw [abs_mul]
          by_cases ht : t.val < g_c
          · rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hδ.pre_bound t ht) (abs_nonneg _)
          · have hu0 : u t = 0 := hu_supp t (le_of_not_gt ht)
            simp [hu0]
      _ = eps * ∑ t : Fin T, |u t| := (Finset.mul_sum _ _ _).symm
  have hd2 : |∑ k : Fin (T - 2), q k * secondDiff T δ k| ≤ M * ∑ k : Fin (T - 2), |q k| := by
    calc |∑ k : Fin (T - 2), q k * secondDiff T δ k|
        ≤ ∑ k : Fin (T - 2), |q k * secondDiff T δ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (T - 2), M * |q k| := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hδ.d2_bound k) (abs_nonneg _)
      _ = M * ∑ k : Fin (T - 2), |q k| := (Finset.mul_sum _ _ _).symm
  linarith

/-- Every weight vector `w` admits an explicit dual decomposition `(u, q)` when `2 ≤ g_c`,
establishing `BddAbove` for `cohortWorstCaseBias` and `worstCaseBias` unconditionally. -/
lemma cohort_bias_bddAbove {T g_c : ℕ} (hg : 2 ≤ g_c) (w : Fin T → ℝ) (eps M : ℝ) :
    BddAbove { b : ℝ | ∃ δ : Fin T → ℝ, InDeltaCohort T g_c eps M δ ∧ b = |cohortBias T w δ| } := by
  let q := backwardDoubleSum T w
  let u : Fin T → ℝ := fun t => if t.val < 2 then w t - d2Transpose T q t else 0
  have hu_supp : ∀ t : Fin T, g_c ≤ t.val → u t = 0 := by
    intro t ht
    have hnt : ¬ t.val < 2 := by omega
    simp only [u, hnt, ↓reduceIte]
  have hdual : ∀ t : Fin T, w t = u t + d2Transpose T q t := by
    intro t
    by_cases ht : t.val < 2
    · simp only [u, ht, ↓reduceIte]; ring
    · have hge2 : 2 ≤ t.val := le_of_not_gt ht
      simp only [u, ht, ↓reduceIte, zero_add, q, d2Transpose_backwardDoubleSum_ge_two w t hge2]
  refine ⟨eps * (∑ t : Fin T, |u t|) + M * (∑ k : Fin (T - 2), |q k|), ?_⟩
  rintro b ⟨δ, hδ, rfl⟩
  exact lemma1_cohort_weak_duality w u q hu_supp hdual hδ

lemma bias_bddAbove (P : Panel) (W : Weights P) (eps M : ℝ) :
    BddAbove { b : ℝ | ∃ δ : Path P, InDelta P eps M δ ∧ b = |bias P W δ| } := by
  have hcoh : ∀ c : Fin P.C, ∃ B : ℝ, ∀ δ : Fin P.T → ℝ,
      InDeltaCohort P.T (P.g c) eps M δ → |cohortBias P.T (W c.succ) δ| ≤ B := by
    intro c
    rcases cohort_bias_bddAbove (P.hg_ge c) (W c.succ) eps M with ⟨B, hB⟩
    exact ⟨B, fun δ hδ => hB ⟨δ, hδ, rfl⟩⟩
  choose B hB using hcoh
  refine ⟨∑ c : Fin P.C, B c, ?_⟩
  rintro b ⟨δ, hδ, rfl⟩
  rw [bias_eq_sum_treated P W hδ]
  calc |∑ c : Fin P.C, cohortBias P.T (W c.succ) (δ c.succ)|
      ≤ ∑ c : Fin P.C, |cohortBias P.T (W c.succ) (δ c.succ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin P.C, B c := Finset.sum_le_sum (fun c _ => hB c (δ c.succ) (hδ.cohort_in c))

lemma abs_bias_le_worstCaseBias {P : Panel} {W : Weights P} {eps M : ℝ} {δ : Path P}
    (hδ : InDelta P eps M δ) :
    |bias P W δ| ≤ worstCaseBias P W eps M :=
  le_csSup (bias_bddAbove P W eps M) ⟨δ, hδ, rfl⟩

lemma bias_le_worstCaseBias {P : Panel} {W : Weights P} {eps M : ℝ} {δ : Path P}
    (hδ : InDelta P eps M δ) :
    bias P W δ ≤ worstCaseBias P W eps M :=
  le_trans (le_abs_self _) (abs_bias_le_worstCaseBias hδ)

/-- **Lemma 1 (Full-Panel Weak LP Duality Upper Bound):**
Any per-cohort dual-feasible certificate `(u_c, q_c)` bounds `worstCaseBias P W eps M`. -/
theorem lemma1_weak_duality {P : Panel} {W : Weights P} {eps M : ℝ}
    (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (u : Fin P.C → Fin P.T → ℝ) (q : Fin P.C → Fin (P.T - 2) → ℝ)
    (hu_supp : ∀ c : Fin P.C, ∀ t : Fin P.T, P.g c ≤ t.val → u c t = 0)
    (hdual : ∀ c : Fin P.C, ∀ t : Fin P.T, W c.succ t = u c t + d2Transpose P.T (q c) t) :
    worstCaseBias P W eps M ≤
      ∑ c : Fin P.C, (eps * (∑ t : Fin P.T, |u c t|) + M * (∑ k : Fin (P.T - 2), |q c k|)) := by
  unfold worstCaseBias
  have hne : { b : ℝ | ∃ δ : Path P, InDelta P eps M δ ∧ b = |bias P W δ| }.Nonempty :=
    ⟨|bias P W (fun _ _ => 0)|, fun _ _ => 0, zero_inDelta P heps hM, rfl⟩
  refine csSup_le hne ?_
  rintro b ⟨δ, hδ, rfl⟩
  rw [bias_eq_sum_treated P W hδ]
  calc |∑ c : Fin P.C, cohortBias P.T (W c.succ) (δ c.succ)|
      ≤ ∑ c : Fin P.C, |cohortBias P.T (W c.succ) (δ c.succ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin P.C, (eps * (∑ t : Fin P.T, |u c t|) + M * (∑ k : Fin (P.T - 2), |q c k|)) :=
        Finset.sum_le_sum (fun c _ =>
          lemma1_cohort_weak_duality (W c.succ) (u c) (q c) (hu_supp c) (hdual c) (hδ.cohort_in c))

/-- Exact primal-dual certification rule: matching primal witness + dual upper bound
fixes `worstCaseBias` identically. -/
theorem worstCaseBias_eq_of_primal_dual {P : Panel} {W : Weights P} {eps M B : ℝ}
    (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (u : Fin P.C → Fin P.T → ℝ) (q : Fin P.C → Fin (P.T - 2) → ℝ)
    (hu_supp : ∀ c : Fin P.C, ∀ t : Fin P.T, P.g c ≤ t.val → u c t = 0)
    (hdual : ∀ c : Fin P.C, ∀ t : Fin P.T, W c.succ t = u c t + d2Transpose P.T (q c) t)
    (hdual_eq : ∑ c : Fin P.C, (eps * (∑ t : Fin P.T, |u c t|) + M * (∑ k : Fin (P.T - 2), |q c k|)) = B)
    (δ : Path P) (hδ : InDelta P eps M δ) (hprimal : |bias P W δ| = B) :
    worstCaseBias P W eps M = B := by
  apply le_antisymm
  · rw [← hdual_eq]
    exact lemma1_weak_duality heps hM u q hu_supp hdual
  · rw [← hprimal]
    exact abs_bias_le_worstCaseBias hδ

/-! ### Part 2: Proposition 1 (Curvature Floor, Closed-Form `Minimax-Bias`, `ε = 0` Collapse) -/

/-- Universal irreducible curvature floor `B_min(M) = M ∑_c ∑_k q*_{c,k}`. -/
def curvatureFloor (P : Panel) (M : ℝ) : ℝ :=
  M * ∑ c : Fin P.C, ∑ k : Fin (P.T - 2), qStar P c k

lemma qStar_eq_backwardDoubleSum (P : Panel) (c : Fin P.C) (k : Fin (P.T - 2)) :
    qStar P c k = if P.g c ≤ k.val + 2 then backwardDoubleSum P.T (P.targetWeight c.succ) k else 0 := rfl

lemma d2Transpose_qStar_post (P : Panel) (c : Fin P.C) (t : Fin P.T) (ht : P.g c ≤ t.val) :
    d2Transpose P.T (qStar P c) t = P.targetWeight c.succ t := by
  have hge2 : 2 ≤ t.val := le_trans (P.hg_ge c) ht
  have heq : d2Transpose P.T (qStar P c) t =
      d2Transpose P.T (backwardDoubleSum P.T (P.targetWeight c.succ)) t := by
    unfold d2Transpose
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : P.g c ≤ k.val + 2
    · simp [qStar_eq_backwardDoubleSum, hk]
    · have hc0 : d2Coeff k.val t.val = 0 := by
        unfold d2Coeff
        have h1 : t.val ≠ k.val + 2 := by omega
        have h2 : t.val ≠ k.val + 1 := by omega
        have h3 : t.val ≠ k.val := by omega
        simp [h1, h2, h3]
      simp [hc0]
  rw [heq]
  exact d2Transpose_backwardDoubleSum_ge_two (P.targetWeight c.succ) t hge2

/-- `weightsMinimaxBias P` is admissible (`Admissible P (weightsMinimaxBias P)`). -/
theorem admissible_minimaxBias (P : Panel) : Admissible P (weightsMinimaxBias P) where
  att_unbiased := fun c t ht => d2Transpose_qStar_post P c t ht
  cohort_fe := by
    intro c
    refine Fin.cases ?_ ?_ c
    · simp only [weightsMinimaxBias, Fin.cases_zero, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      simp [sum_d2Transpose]
    · intro c'
      simpa [weightsMinimaxBias] using sum_d2Transpose P.T (qStar P c')
  time_fe := by
    intro t
    rw [Fin.sum_univ_succ]
    simp [weightsMinimaxBias]

/-- Canonical post-treatment quadratic adversary `δ^{quad}`: zero on pre-periods,
`M * (t - g_c + 1)(t - g_c + 2) / 2` on post-periods. -/
def deltaQuadCohort (T g_c : ℕ) (M : ℝ) (t : Fin T) : ℝ :=
  if g_c ≤ t.val then M * (((t.val - g_c + 1 : ℕ) : ℝ) * ((t.val - g_c + 2 : ℕ) : ℝ) / 2) else 0

lemma deltaQuadCohort_inDelta (T g_c : ℕ) {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M) :
    InDeltaCohort T g_c eps M (deltaQuadCohort T g_c M) where
  pre_bound := by
    intro t ht
    have hng : ¬ g_c ≤ t.val := not_le.mpr ht
    simp [deltaQuadCohort, hng, heps]
  d2_bound := by
    intro k
    unfold secondDiff deltaQuadCohort
    by_cases h2 : g_c ≤ k.val + 2
    · by_cases h1 : g_c ≤ k.val + 1
      · by_cases h0 : g_c ≤ k.val
        · have ha : ((k.val + 2 - g_c + 1 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 3 := by
            exact_mod_cast (show k.val + 2 - g_c + 1 = k.val - g_c + 3 by omega)
          have hb : ((k.val + 2 - g_c + 2 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 4 := by
            exact_mod_cast (show k.val + 2 - g_c + 2 = k.val - g_c + 4 by omega)
          have hc : ((k.val + 1 - g_c + 1 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 2 := by
            exact_mod_cast (show k.val + 1 - g_c + 1 = k.val - g_c + 2 by omega)
          have hd : ((k.val + 1 - g_c + 2 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 3 := by
            exact_mod_cast (show k.val + 1 - g_c + 2 = k.val - g_c + 3 by omega)
          have he : ((k.val - g_c + 1 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show k.val - g_c + 1 = k.val - g_c + 1 by omega)
          have hf : ((k.val - g_c + 2 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 2 := by
            exact_mod_cast (show k.val - g_c + 2 = k.val - g_c + 2 by omega)
          simp only [h2, h1, h0, ↓reduceIte, ha, hb, hc, hd, he, hf]
          have hval :
              M * ((((k.val - g_c : ℕ) : ℝ) + 3) * (((k.val - g_c : ℕ) : ℝ) + 4) / 2) -
              2 * (M * ((((k.val - g_c : ℕ) : ℝ) + 2) * (((k.val - g_c : ℕ) : ℝ) + 3) / 2)) +
              M * ((((k.val - g_c : ℕ) : ℝ) + 1) * (((k.val - g_c : ℕ) : ℝ) + 2) / 2) = M := by ring
          rw [hval, abs_of_nonneg hM]
        · have heq : g_c = k.val + 1 := by omega
          have ha : k.val + 2 - g_c + 1 = 2 := by omega
          have hb : k.val + 2 - g_c + 2 = 3 := by omega
          have hc : k.val + 1 - g_c + 1 = 1 := by omega
          have hd : k.val + 1 - g_c + 2 = 2 := by omega
          simp only [h2, h1, h0, ↓reduceIte, ha, hb, hc, hd, Nat.cast_ofNat, Nat.cast_one]
          have hval : M * ((2 : ℝ) * 3 / 2) - 2 * (M * ((1 : ℝ) * 2 / 2)) + 0 = M := by ring
          rw [hval, abs_of_nonneg hM]
      · have h0 : ¬ g_c ≤ k.val := by omega
        have ha : k.val + 2 - g_c + 1 = 1 := by omega
        have hb : k.val + 2 - g_c + 2 = 2 := by omega
        simp only [h2, h1, h0, ↓reduceIte, ha, hb, Nat.cast_ofNat, Nat.cast_one]
        have hval : M * ((1 : ℝ) * 2 / 2) - 2 * 0 + 0 = M := by ring
        rw [hval, abs_of_nonneg hM]
    · have h1 : ¬ g_c ≤ k.val + 1 := by omega
      have h0 : ¬ g_c ≤ k.val := by omega
      simp [h2, h1, h0, hM]

lemma secondDiff_deltaQuadCohort_post (T g_c : ℕ) (M : ℝ) (k : Fin (T - 2)) (hk : g_c ≤ k.val + 2) :
    secondDiff T (deltaQuadCohort T g_c M) k = M := by
  unfold secondDiff deltaQuadCohort
  by_cases h1 : g_c ≤ k.val + 1
  · by_cases h0 : g_c ≤ k.val
    · have ha : ((k.val + 2 - g_c + 1 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 3 := by
        exact_mod_cast (show k.val + 2 - g_c + 1 = k.val - g_c + 3 by omega)
      have hb : ((k.val + 2 - g_c + 2 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 4 := by
        exact_mod_cast (show k.val + 2 - g_c + 2 = k.val - g_c + 4 by omega)
      have hc : ((k.val + 1 - g_c + 1 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 2 := by
        exact_mod_cast (show k.val + 1 - g_c + 1 = k.val - g_c + 2 by omega)
      have hd : ((k.val + 1 - g_c + 2 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 3 := by
        exact_mod_cast (show k.val + 1 - g_c + 2 = k.val - g_c + 3 by omega)
      have he : ((k.val - g_c + 1 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k.val - g_c + 1 = k.val - g_c + 1 by omega)
      have hf : ((k.val - g_c + 2 : ℕ) : ℝ) = ((k.val - g_c : ℕ) : ℝ) + 2 := by
        exact_mod_cast (show k.val - g_c + 2 = k.val - g_c + 2 by omega)
      simp only [hk, h1, h0, ↓reduceIte, ha, hb, hc, hd, he, hf]; ring
    · have ha : k.val + 2 - g_c + 1 = 2 := by omega
      have hb : k.val + 2 - g_c + 2 = 3 := by omega
      have hc : k.val + 1 - g_c + 1 = 1 := by omega
      have hd : k.val + 1 - g_c + 2 = 2 := by omega
      simp only [hk, h1, h0, ↓reduceIte, ha, hb, hc, hd]; ring
  · have h0 : ¬ g_c ≤ k.val := by omega
    have ha : k.val + 2 - g_c + 1 = 1 := by omega
    have hb : k.val + 2 - g_c + 2 = 2 := by omega
    simp only [hk, h1, h0, ↓reduceIte, ha, hb]; ring

def deltaQuad (P : Panel) (M : ℝ) : Path P :=
  Fin.cases (fun _ => 0) (fun c => deltaQuadCohort P.T (P.g c) M)

lemma deltaQuad_inDelta (P : Panel) {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M) :
    InDelta P eps M (deltaQuad P M) where
  zero_nt := fun _ => rfl
  cohort_in := fun c => deltaQuadCohort_inDelta P.T (P.g c) heps hM

lemma bias_deltaQuad_eq_curvatureFloor {P : Panel} {W : Weights P} (hW : Admissible P W) (M : ℝ) :
    bias P W (deltaQuad P M) = curvatureFloor P M := by
  have hzero : ∀ c : Fin P.C, ∀ t : Fin P.T, ¬ P.g c ≤ t.val → deltaQuad P M c.succ t = 0 := by
    intro c t hnt; simp [deltaQuad, deltaQuadCohort, hnt]
  have h1 : bias P W (deltaQuad P M) = bias P (weightsMinimaxBias P) (deltaQuad P M) := by
    unfold bias cohortBias
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [deltaQuad, Fin.cases_zero, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun t _ => ?_))
    by_cases ht : P.g c ≤ t.val
    · rw [hW.att_unbiased c t ht, (admissible_minimaxBias P).att_unbiased c t ht]
    · simp [deltaQuadCohort, ht]
  rw [h1]
  unfold bias cohortBias weightsMinimaxBias curvatureFloor
  rw [Fin.sum_univ_succ]
  simp only [deltaQuad, Fin.cases_zero, mul_zero, Finset.sum_const_zero, zero_add, Fin.cases_succ]
  have hcoh : ∀ c : Fin P.C,
      ∑ t : Fin P.T, d2Transpose P.T (qStar P c) t * deltaQuadCohort P.T (P.g c) M t =
      M * ∑ k : Fin (P.T - 2), qStar P c k := by
    intro c
    rw [sum_d2Transpose_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : P.g c ≤ k.val + 2
    · rw [secondDiff_deltaQuadCohort_post P.T (P.g c) M k hk]; ring
    · simp [qStar, hk]
  simp_rw [hcoh]
  rw [← Finset.mul_sum]

/-- **Proposition 1(a) (Universal Curvature Floor):**
Every admissible estimator has worst-case bias at least `B_min(M)`. -/
theorem proposition1_curvature_floor {P : Panel} {W : Weights P} (hW : Admissible P W)
    {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M) :
    curvatureFloor P M ≤ worstCaseBias P W eps M := by
  have h := bias_le_worstCaseBias (W := W) (deltaQuad_inDelta P heps hM)
  rwa [bias_deltaQuad_eq_curvatureFloor hW M] at h

/-- **Proposition 1(b) (Closed-Form `Minimax-Bias` Attains `B_min(M)` Identically for All `ε ≥ 0`):** -/
theorem proposition1_minimaxBias_attains (P : Panel) {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M) :
    worstCaseBias P (weightsMinimaxBias P) eps M = curvatureFloor P M := by
  apply le_antisymm
  · have hup := lemma1_weak_duality (W := weightsMinimaxBias P) heps hM
      (fun _ _ => 0) (qStar P)
      (fun _ _ _ => rfl)
      (fun c t => by simp [weightsMinimaxBias])
    have hsimp :
        ∑ c : Fin P.C, (eps * (∑ _ : Fin P.T, |(0 : ℝ)|) + M * (∑ k : Fin (P.T - 2), |qStar P c k|)) =
        curvatureFloor P M := by
      unfold curvatureFloor
      simp only [abs_zero, Finset.sum_const_zero, mul_zero, zero_add]
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun c _ =>
        Finset.sum_congr rfl (fun k _ => abs_of_nonneg (qStar_nonneg P c k)))
    linarith
  · exact proposition1_curvature_floor (admissible_minimaxBias P) heps hM

/-- **Proposition 1 Corollary (Zero-Pre-Trend Collapse):**
When `ε = 0`, EVERY admissible estimator attains the exact same worst-case bias `B_min(M)`. -/
theorem proposition1_zero_eps_collapse {P : Panel} {W : Weights P} (hW : Admissible P W)
    {M : ℝ} (hM : 0 ≤ M) :
    worstCaseBias P W 0 M = curvatureFloor P M := by
  apply le_antisymm
  · unfold worstCaseBias
    have hne : { b : ℝ | ∃ δ : Path P, InDelta P 0 M δ ∧ b = |bias P W δ| }.Nonempty :=
      ⟨|bias P W (fun _ _ => 0)|, fun _ _ => 0, zero_inDelta P le_rfl hM, rfl⟩
    refine csSup_le hne ?_
    rintro b ⟨δ, hδ, rfl⟩
    have heq : bias P W δ = bias P (weightsMinimaxBias P) δ := by
      rw [bias_eq_sum_treated P W hδ, bias_eq_sum_treated P (weightsMinimaxBias P) hδ]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      unfold cohortBias
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases ht : P.g c ≤ t.val
      · rw [hW.att_unbiased c t ht, (admissible_minimaxBias P).att_unbiased c t ht]
      · have h0 : δ c.succ t = 0 := abs_nonpos_iff.mp ((hδ.cohort_in c).pre_bound t (lt_of_not_ge ht))
        simp [h0]
    rw [heq, ← proposition1_minimaxBias_attains P le_rfl hM]
    exact abs_bias_le_worstCaseBias hδ
  · exact proposition1_curvature_floor hW le_rfl hM

/-! ### Part 3: Theorem 1 (Non-Positive Pre-Weight Dominance of `CS-NT` & `C = 1` Dominance Over `BJS`) -/

/-- Step expansion from `(g_c - 1)` backward by `r` steps using second differences:
`δ(g_c - 1 - r) = δ(g_c - 1) - r * (δ(g_c - 1) - δ(g_c - 2)) + ∑_{j=0}^{r-2} (r - 1 - j) * (D₂ δ)_{g_c - 2 - r + 1 + j}`.
We prove the clean upper bound directly by induction on `r`. -/
lemma entering_slope_bound_aux {T : ℕ} (δ : Fin T → ℝ) {M : ℝ}
    (hd2 : ∀ k : Fin (T - 2), |secondDiff T δ k| ≤ M)
    (m : ℕ) (hm : m < T) (hm1 : 1 ≤ m) :
    ∀ r : ℕ, r ≤ m →
      δ ⟨m - r, by omega⟩ ≤
        δ ⟨m, hm⟩ - (r : ℝ) * (δ ⟨m, hm⟩ - δ ⟨m - 1, by omega⟩) +
        ((r : ℝ) * ((r : ℝ) - 1) / 2) * M := by
  intro r
  induction r with
  | zero =>
    intro _; simp
  | succ r ih =>
    intro hr
    -- First show step bound: δ(m - r) - δ(m - (r+1)) ≥ (δ(m) - δ(m-1)) - r * M
    have hstep : ∀ j : ℕ, j < m →
        δ ⟨m, hm⟩ - δ ⟨m - 1, by omega⟩ - (j : ℝ) * M ≤
          δ ⟨m - j, by omega⟩ - δ ⟨m - (j + 1), by omega⟩ := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ihj =>
        intro hj
        have hprev := ihj (by omega)
        have hk_lt : m - (j + 2) < T - 2 := by omega
        have hsd := hd2 ⟨m - (j + 2), hk_lt⟩
        have hsd_le : secondDiff T δ ⟨m - (j + 2), hk_lt⟩ ≤ M := (abs_le.mp hsd).2
        unfold secondDiff at hsd_le
        have hidx2 : (⟨m - (j + 2) + 2, by omega⟩ : Fin T) = ⟨m - j, by omega⟩ :=
          Fin.ext (show m - (j + 2) + 2 = m - j by omega)
        have hidx1 : (⟨m - (j + 2) + 1, by omega⟩ : Fin T) = ⟨m - (j + 1), by omega⟩ :=
          Fin.ext (show m - (j + 2) + 1 = m - (j + 1) by omega)
        rw [hidx2, hidx1] at hsd_le
        have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
    have hprev := ih (by omega)
    have hst := hstep r (by omega)
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- For every `δ ∈ Δ_c(ε, M)` and every `1 ≤ r ≤ g_c - 1`, the entering slope satisfies
`δ(g_c - 1) - δ(g_c - 2) ≤ 2ε / r + ((r - 1) / 2) * M`. -/
lemma entering_slope_le {T g_c : ℕ} (hg : 2 ≤ g_c) (hgT : g_c < T) {eps M : ℝ}
    {δ : Fin T → ℝ} (hδ : InDeltaCohort T g_c eps M δ)
    (r : ℕ) (hr1 : 1 ≤ r) (hrg : r ≤ g_c - 1) :
    δ ⟨g_c - 1, by omega⟩ - δ ⟨g_c - 2, by omega⟩ ≤
      2 * eps / (r : ℝ) + ((r : ℝ) - 1) / 2 * M := by
  have hm_lt : g_c - 1 < T := by omega
  have haux := entering_slope_bound_aux δ hδ.d2_bound (g_c - 1) hm_lt (by omega) r hrg
  have htop : δ ⟨g_c - 1, hm_lt⟩ ≤ eps :=
    (abs_le.mp (hδ.pre_bound ⟨g_c - 1, hm_lt⟩ (show g_c - 1 < g_c by omega))).2
  have hbot : -eps ≤ δ ⟨g_c - 1 - r, by omega⟩ :=
    (abs_le.mp (hδ.pre_bound ⟨g_c - 1 - r, by omega⟩ (show g_c - 1 - r < g_c by omega))).1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hmul : (r : ℝ) * (δ ⟨g_c - 1, hm_lt⟩ - δ ⟨g_c - 2, by omega⟩) ≤
      2 * eps + ((r : ℝ) * ((r : ℝ) - 1) / 2) * M := by
    have hidx : (⟨g_c - 1 - 1, by omega⟩ : Fin T) = ⟨g_c - 2, by omega⟩ :=
      Fin.ext (show g_c - 1 - 1 = g_c - 2 by omega)
    rw [hidx] at haux
    linarith
  have hdiv := (le_div_iff₀' hrpos).mpr hmul
  calc δ ⟨g_c - 1, by omega⟩ - δ ⟨g_c - 2, by omega⟩
      ≤ (2 * eps + (r : ℝ) * ((r : ℝ) - 1) / 2 * M) / (r : ℝ) := hdiv
    _ = 2 * eps / (r : ℝ) + ((r : ℝ) - 1) / 2 * M := by
        have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
        field_simp [hrne]

/-- Exact `CS-NT` cohort decomposition:
`csntTreated P c = d2Transpose (qStar P c) + qStar(g_c - 2) * (e_{g_c - 1} - e_{g_c - 2})`. -/
lemma csntTreated_decomp (P : Panel) (c : Fin P.C) (t : Fin P.T) :
    csntTreated P c t =
      d2Transpose P.T (qStar P c) t +
      (if t.val = P.g c - 1 then qStar P c ⟨P.g c - 2, by have := P.hg_ge c; have := P.hg_lt c; omega⟩ else 0) -
      (if t.val = P.g c - 2 then qStar P c ⟨P.g c - 2, by have := P.hg_ge c; have := P.hg_lt c; omega⟩ else 0) := by
  have hg2 := P.hg_ge c
  have hgT := P.hg_lt c
  set k0 : Fin (P.T - 2) := ⟨P.g c - 2, by omega⟩
  set rhs : Fin P.T → ℝ := fun s =>
    d2Transpose P.T (qStar P c) s +
    (if s.val = P.g c - 1 then qStar P c k0 else 0) -
    (if s.val = P.g c - 2 then qStar P c k0 else 0)
  have hsum_rhs : ∑ s : Fin P.T, rhs s = 0 := by
    have hlt1 : P.g c - 1 < P.T := by omega
    have hlt2 : P.g c - 2 < P.T := by omega
    have h1 : ∑ s : Fin P.T, (if s.val = P.g c - 1 then qStar P c k0 else 0) = qStar P c k0 := by
      have hrew : ∀ s : Fin P.T, (if s.val = P.g c - 1 then qStar P c k0 else 0) =
          (if s = ⟨P.g c - 1, hlt1⟩ then qStar P c k0 else 0) := by
        intro s
        have heq : (s.val = P.g c - 1) ↔ (s = ⟨P.g c - 1, hlt1⟩) :=
          ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        simp [heq]
      simp_rw [hrew]; simp [Finset.sum_ite_eq']
    have h2 : ∑ s : Fin P.T, (if s.val = P.g c - 2 then qStar P c k0 else 0) = qStar P c k0 := by
      have hrew : ∀ s : Fin P.T, (if s.val = P.g c - 2 then qStar P c k0 else 0) =
          (if s = ⟨P.g c - 2, hlt2⟩ then qStar P c k0 else 0) := by
        intro s
        have heq : (s.val = P.g c - 2) ↔ (s = ⟨P.g c - 2, hlt2⟩) :=
          ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        simp [heq]
      simp_rw [hrew]; simp [Finset.sum_ite_eq']
    simp only [rhs, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_d2Transpose, h1, h2]
    ring
  have hother : ∀ s : Fin P.T, s.val ≠ P.g c - 1 → csntTreated P c s = rhs s := by
    intro s hs
    by_cases hge : P.g c ≤ s.val
    · have hne2 : s.val ≠ P.g c - 2 := by omega
      simp [csntTreated, rhs, hge, hs, hne2, d2Transpose_qStar_post P c s hge]
    · by_cases heq2 : s.val = P.g c - 2
      · have hd2 : d2Transpose P.T (qStar P c) s = qStar P c k0 := by
          unfold d2Transpose
          have hrew : ∀ k : Fin (P.T - 2),
              qStar P c k * d2Coeff k.val s.val = if k = k0 then qStar P c k0 else 0 := by
            intro k
            by_cases hk : k = k0
            · subst hk
              have hc1 : d2Coeff k0.val s.val = 1 := by
                unfold d2Coeff
                have h1 : s.val ≠ k0.val + 2 := by simp [k0]; omega
                have h2 : s.val ≠ k0.val + 1 := by simp [k0]; omega
                have h3 : s.val = k0.val := by simp [k0]; omega
                simp [h1, h2, h3]
              simp [hc1]
            · by_cases hkg : P.g c ≤ k.val + 2
              · have hc0 : d2Coeff k.val s.val = 0 := by
                  unfold d2Coeff
                  have hne_k : k.val ≠ P.g c - 2 := fun h => hk (Fin.ext (by simp [k0]; omega))
                  have h1 : s.val ≠ k.val + 2 := by omega
                  have h2 : s.val ≠ k.val + 1 := by omega
                  have h3 : s.val ≠ k.val := by omega
                  simp [h1, h2, h3]
                simp [hk, hc0]
              · simp [hk, qStar, hkg]
          simp_rw [hrew]; simp [Finset.sum_ite_eq']
        simp only [csntTreated, rhs, hge, hs, ↓reduceIte, hd2]
        simp only [heq2, ↓reduceIte]
        ring
      · have hd2 : d2Transpose P.T (qStar P c) s = 0 := by
          unfold d2Transpose
          refine Finset.sum_eq_zero (fun k _ => ?_)
          by_cases hkg : P.g c ≤ k.val + 2
          · have hc0 : d2Coeff k.val s.val = 0 := by
              unfold d2Coeff
              have h1 : s.val ≠ k.val + 2 := by omega
              have h2 : s.val ≠ k.val + 1 := by omega
              have h3 : s.val ≠ k.val := by omega
              simp [h1, h2, h3]
            simp [hc0]
          · simp [qStar, hkg]
        simp only [csntTreated, rhs, hge, hs, ↓reduceIte, hd2]
        simp only [heq2, ↓reduceIte]
        ring
  by_cases ht1 : t.val = P.g c - 1
  · have hsum_diff : ∑ s : Fin P.T, (csntTreated P c s - rhs s) = 0 := by
      rw [Finset.sum_sub_distrib, sum_csntTreated, hsum_rhs, sub_self]
    have hsing : ∑ s : Fin P.T, (csntTreated P c s - rhs s) = csntTreated P c t - rhs t := by
      have hrew : ∀ s : Fin P.T, csntTreated P c s - rhs s =
          if s = t then csntTreated P c t - rhs t else 0 := by
        intro s
        by_cases hst : s = t
        · subst hst; simp
        · have hne : s.val ≠ P.g c - 1 := fun h => hst (Fin.ext (by omega))
          simp [hst, hother s hne]
      rw [Finset.sum_congr rfl (fun s _ => hrew s)]
      simp [Finset.sum_ite_eq']
    linarith
  · exact hother t ht1

/-- Cohort bias formula for `CS-NT`:
`cohortBias (csntTreated P c) δ = q*(g_c-2) * (δ(g_c-1) - δ(g_c-2)) + ∑_k q*(k) * (D₂ δ)_k`. -/
lemma cohortBias_csnt (P : Panel) (c : Fin P.C) (δ : Fin P.T → ℝ) :
    cohortBias P.T (csntTreated P c) δ =
      qStar P c ⟨P.g c - 2, by have := P.hg_ge c; have := P.hg_lt c; omega⟩ *
        (δ ⟨P.g c - 1, by have := P.hg_lt c; omega⟩ - δ ⟨P.g c - 2, by have := P.hg_lt c; omega⟩) +
      ∑ k : Fin (P.T - 2), qStar P c k * secondDiff P.T δ k := by
  have hg2 := P.hg_ge c
  have hgT := P.hg_lt c
  set k0 : Fin (P.T - 2) := ⟨P.g c - 2, by omega⟩
  unfold cohortBias
  have hrew : ∀ t : Fin P.T, csntTreated P c t * δ t =
      d2Transpose P.T (qStar P c) t * δ t +
      (if t = ⟨P.g c - 1, by omega⟩ then qStar P c k0 * δ t else 0) -
      (if t = ⟨P.g c - 2, by omega⟩ then qStar P c k0 * δ t else 0) := by
    intro t
    rw [csntTreated_decomp P c t]
    have h1 : (t.val = P.g c - 1) ↔ (t = ⟨P.g c - 1, by omega⟩) :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have h2 : (t.val = P.g c - 2) ↔ (t = ⟨P.g c - 2, by omega⟩) :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [h1, h2]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_d2Transpose_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Optimal ramp horizon `r* ∈ {1, ..., g_c - 1}` minimizing `2ε / r + ((r - 1) / 2) M`. -/
def rampObj (eps M : ℝ) (r : ℕ) : ℝ :=
  2 * eps / (r : ℝ) + ((r : ℝ) - 1) / 2 * M

lemma exists_optimal_ramp_r {g_c : ℕ} (hg : 2 ≤ g_c) (eps M : ℝ) :
    ∃ rStar : ℕ, 1 ≤ rStar ∧ rStar ≤ g_c - 1 ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ g_c - 1 → rampObj eps M rStar ≤ rampObj eps M r := by
  have hne : (Finset.Icc 1 (g_c - 1)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rcases Finset.exists_min_image (Finset.Icc 1 (g_c - 1)) (rampObj eps M) hne with ⟨r, hr, hmin⟩
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hrg⟩
  exact ⟨r, hr1, hrg, fun r' hr1' hrg' => hmin r' (Finset.mem_Icc.mpr ⟨hr1', hrg'⟩)⟩

/-- Explicit convex non-decreasing ramp `δ*` achieving `WorstCaseBias(CS-NT)` on cohort `c`. -/
def csntRampCohort (T g_c rStar : ℕ) (eps M : ℝ) (t : Fin T) : ℝ :=
  let sStar := rampObj eps M rStar
  if t.val ≤ g_c - 1 then
    let j := g_c - 1 - t.val
    if j ≤ rStar then
      eps - (j : ℝ) * sStar + ((j : ℝ) * ((j : ℝ) - 1) / 2) * M
    else -eps
  else
    let k := t.val - (g_c - 1)
    eps + (k : ℝ) * sStar + ((k : ℝ) * ((k : ℝ) + 1) / 2) * M

/-- Helper: algebraic comparison of `rampObj` at `rStar` vs `rStar - 1` gives `sStar ≥ (rStar - 1) M`. -/
lemma rampObj_ge_prev {g_c rStar : ℕ} {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hr1 : 1 ≤ rStar) (hrg : rStar ≤ g_c - 1)
    (hmin : ∀ r : ℕ, 1 ≤ r → r ≤ g_c - 1 → rampObj eps M rStar ≤ rampObj eps M r) :
    ((rStar : ℝ) - 1) * M ≤ rampObj eps M rStar := by
  by_cases h1 : rStar = 1
  · subst h1
    unfold rampObj
    simp; linarith
  · have hr2 : 2 ≤ rStar := by omega
    have hcmp := hmin (rStar - 1) (by omega) (by omega)
    unfold rampObj at hcmp ⊢
    have hrpos : (0 : ℝ) < (rStar : ℝ) := by exact_mod_cast (by omega : 0 < rStar)
    have hr1pos : (0 : ℝ) < ((rStar - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < rStar - 1)
    have hcast : ((rStar - 1 : ℕ) : ℝ) = (rStar : ℝ) - 1 := by
      have : rStar - 1 + 1 = rStar := by omega
      have hc : ((rStar - 1 : ℕ) : ℝ) + 1 = (rStar : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast] at hcmp hr1pos
    have hne1 : (rStar : ℝ) ≠ 0 := ne_of_gt hrpos
    have hne2 : (rStar : ℝ) - 1 ≠ 0 := ne_of_gt hr1pos
    -- From 2ε/r + (r-1)/2 M ≤ 2ε/(r-1) + (r-2)/2 M, we get M/2 ≤ 2ε/(r(r-1)), so (r-1)M/2 ≤ 2ε/r!
    have hdiff : M / 2 ≤ 2 * eps / ((rStar : ℝ) * ((rStar : ℝ) - 1)) := by
      have hsub : 2 * eps / ((rStar : ℝ) - 1) - 2 * eps / (rStar : ℝ) =
          2 * eps / ((rStar : ℝ) * ((rStar : ℝ) - 1)) := by field_simp [hne1, hne2]; ring
      linarith
    have hmul : ((rStar : ℝ) - 1) * (M / 2) ≤ 2 * eps / (rStar : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hdiff (le_of_lt hr1pos)
      have hsimp : ((rStar : ℝ) - 1) * (2 * eps / ((rStar : ℝ) * ((rStar : ℝ) - 1))) =
          2 * eps / (rStar : ℝ) := by field_simp [hne1, hne2]
      linarith
    linarith

/-- Helper: algebraic comparison at `rStar + 1` (when `rStar < g_c - 1`) bounds the kink second difference. -/
lemma rampObj_le_next {g_c rStar : ℕ} {eps M : ℝ}
    (hr1 : 1 ≤ rStar) (hrlt : rStar < g_c - 1)
    (hmin : ∀ r : ℕ, 1 ≤ r → r ≤ g_c - 1 → rampObj eps M rStar ≤ rampObj eps M r) :
    rampObj eps M rStar - ((rStar : ℝ) - 1) * M ≤ M := by
  have hcmp := hmin (rStar + 1) (by omega) (by omega)
  unfold rampObj at hcmp ⊢
  have hrpos : (0 : ℝ) < (rStar : ℝ) := by exact_mod_cast (by omega : 0 < rStar)
  have hr1pos : (0 : ℝ) < ((rStar + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < rStar + 1)
  have hcast : ((rStar + 1 : ℕ) : ℝ) = (rStar : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hcmp hr1pos
  have hne1 : (rStar : ℝ) ≠ 0 := ne_of_gt hrpos
  have hne2 : (rStar : ℝ) + 1 ≠ 0 := ne_of_gt hr1pos
  have hdiff : 2 * eps / ((rStar : ℝ) * ((rStar : ℝ) + 1)) ≤ M / 2 := by
    have hsub : 2 * eps / (rStar : ℝ) - 2 * eps / ((rStar : ℝ) + 1) =
        2 * eps / ((rStar : ℝ) * ((rStar : ℝ) + 1)) := by field_simp [hne1, hne2]; ring
    linarith
  have hmul : 2 * eps / (rStar : ℝ) ≤ ((rStar : ℝ) + 1) * (M / 2) := by
    have hm := mul_le_mul_of_nonneg_left hdiff (le_of_lt hr1pos)
    have hsimp : ((rStar : ℝ) + 1) * (2 * eps / ((rStar : ℝ) * ((rStar : ℝ) + 1))) =
        2 * eps / (rStar : ℝ) := by field_simp [hne1, hne2]
    linarith
  linarith

/-- Feasibility and extremal properties of the explicit convex ramp `csntRampCohort`. -/
lemma csntRampCohort_inDelta {T g_c rStar : ℕ} (hg : 2 ≤ g_c) (hgT : g_c < T)
    {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hr1 : 1 ≤ rStar) (hrg : rStar ≤ g_c - 1)
    (hmin : ∀ r : ℕ, 1 ≤ r → r ≤ g_c - 1 → rampObj eps M rStar ≤ rampObj eps M r) :
    InDeltaCohort T g_c eps M (csntRampCohort T g_c rStar eps M) := by
  have hs_ge := rampObj_ge_prev heps hM hr1 hrg hmin
  have hrpos : (0 : ℝ) < (rStar : ℝ) := by exact_mod_cast (by omega : 0 < rStar)
  have hrne : (rStar : ℝ) ≠ 0 := ne_of_gt hrpos
  -- Value of ramp at j = rStar is exactly -eps
  have hat_rStar :
      eps - (rStar : ℝ) * rampObj eps M rStar + ((rStar : ℝ) * ((rStar : ℝ) - 1) / 2) * M = -eps := by
    unfold rampObj; field_simp [hrne]; ring
  constructor
  · -- Pre-period bound: |δ(t)| ≤ eps for t < g_c
    intro t ht
    have htle : t.val ≤ g_c - 1 := by omega
    unfold csntRampCohort
    simp only [htle, ↓reduceIte]
    set j := g_c - 1 - t.val
    by_cases hj : j ≤ rStar
    · simp only [hj, ↓reduceIte]
      -- Value is decreasing in j on [0, rStar], bounded between value at rStar (-eps) and value at 0 (+eps)
      have hj_le : (j : ℝ) ≤ (rStar : ℝ) := by exact_mod_cast hj
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hdiff_upper :
          eps - (j : ℝ) * rampObj eps M rStar + (j : ℝ) * ((j : ℝ) - 1) / 2 * M ≤ eps := by
        have h1 : (j : ℝ) * ((j : ℝ) - 1) / 2 * M ≤ (j : ℝ) * ((rStar : ℝ) - 1) * M := by
          have hstep : ((j : ℝ) - 1) / 2 ≤ (rStar : ℝ) - 1 := by
            have hr1' : (1 : ℝ) ≤ (rStar : ℝ) := by exact_mod_cast hr1
            linarith
          have hm := mul_le_mul_of_nonneg_right hstep hM
          have hm2 := mul_le_mul_of_nonneg_left hm hj_nn
          linarith
        have h2 : (j : ℝ) * ((rStar : ℝ) - 1) * M ≤ (j : ℝ) * rampObj eps M rStar := by
          have := mul_le_mul_of_nonneg_left hs_ge hj_nn
          linarith
        linarith
      have hdiff_lower :
          -eps ≤ eps - (j : ℝ) * rampObj eps M rStar + (j : ℝ) * ((j : ℝ) - 1) / 2 * M := by
        by_cases hjeq : j = rStar
        · rw [hjeq, hat_rStar]
        · have hj_lt : (j : ℝ) ≤ (rStar : ℝ) - 1 := by
            have : j + 1 ≤ rStar := by omega
            have hc : (j : ℝ) + 1 ≤ (rStar : ℝ) := by exact_mod_cast this
            linarith
          rw [← hat_rStar]
          have hfac :
              (eps - (j : ℝ) * rampObj eps M rStar + (j : ℝ) * ((j : ℝ) - 1) / 2 * M) -
              (eps - (rStar : ℝ) * rampObj eps M rStar + (rStar : ℝ) * ((rStar : ℝ) - 1) / 2 * M) =
              ((rStar : ℝ) - (j : ℝ)) * (rampObj eps M rStar - ((rStar : ℝ) + (j : ℝ) - 1) / 2 * M) := by
            ring
          have h1 : 0 ≤ (rStar : ℝ) - (j : ℝ) := by linarith
          have h2 : ((rStar : ℝ) + (j : ℝ) - 1) / 2 * M ≤ ((rStar : ℝ) - 1) * M := by
            have : ((rStar : ℝ) + (j : ℝ) - 1) / 2 ≤ (rStar : ℝ) - 1 := by linarith
            exact mul_le_mul_of_nonneg_right this hM
          have h3 : 0 ≤ rampObj eps M rStar - ((rStar : ℝ) + (j : ℝ) - 1) / 2 * M := by linarith
          have hprod := mul_nonneg h1 h3
          linarith
      exact abs_le.mpr ⟨hdiff_lower, hdiff_upper⟩
    · simp only [hj, ↓reduceIte, abs_neg, abs_of_nonneg heps, le_rfl]
  · -- Smoothness bound |secondDiff| ≤ M for all k < T - 2
    intro k
    unfold secondDiff csntRampCohort
    -- Split cases relative to g_c - 1 and g_c - 1 - rStar
    by_cases hge_post : g_c - 1 ≤ k.val
    · -- All three points k, k+1, k+2 are ≥ g_c - 1 (post-treatment quadratic: secondDiff = M)
      by_cases hk0 : k.val = g_c - 1
      · have h2 : ¬ k.val + 2 ≤ g_c - 1 := by omega
        have h1 : ¬ k.val + 1 ≤ g_c - 1 := by omega
        have h0 : k.val ≤ g_c - 1 := by omega
        have hj0 : g_c - 1 - k.val = 0 := by omega
        have ha : k.val + 2 - (g_c - 1) = 2 := by omega
        have hb : k.val + 1 - (g_c - 1) = 1 := by omega
        simp only [h2, h1, h0, hj0, Nat.zero_le, ↓reduceIte, ha, hb, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
        have hval : (eps + 2 * rampObj eps M rStar + 2 * (2 + 1) / 2 * M) -
            2 * (eps + 1 * rampObj eps M rStar + 1 * (1 + 1) / 2 * M) +
            (eps - 0 * rampObj eps M rStar + 0 * (0 - 1) / 2 * M) = M := by ring
        rw [hval, abs_of_nonneg hM]
      · have h2 : ¬ k.val + 2 ≤ g_c - 1 := by omega
        have h1 : ¬ k.val + 1 ≤ g_c - 1 := by omega
        have h0 : ¬ k.val ≤ g_c - 1 := by omega
        have ha : ((k.val + 2 - (g_c - 1) : ℕ) : ℝ) = ((k.val - (g_c - 1) : ℕ) : ℝ) + 2 := by
          exact_mod_cast (show k.val + 2 - (g_c - 1) = k.val - (g_c - 1) + 2 by omega)
        have hb : ((k.val + 1 - (g_c - 1) : ℕ) : ℝ) = ((k.val - (g_c - 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show k.val + 1 - (g_c - 1) = k.val - (g_c - 1) + 1 by omega)
        simp only [h2, h1, h0, ↓reduceIte, ha, hb]
        have hval :
            (eps + (((k.val - (g_c - 1) : ℕ) : ℝ) + 2) * rampObj eps M rStar +
              (((k.val - (g_c - 1) : ℕ) : ℝ) + 2) * ((((k.val - (g_c - 1) : ℕ) : ℝ) + 2) + 1) / 2 * M) -
            2 * (eps + (((k.val - (g_c - 1) : ℕ) : ℝ) + 1) * rampObj eps M rStar +
              (((k.val - (g_c - 1) : ℕ) : ℝ) + 1) * ((((k.val - (g_c - 1) : ℕ) : ℝ) + 1) + 1) / 2 * M) +
            (eps + ((k.val - (g_c - 1) : ℕ) : ℝ) * rampObj eps M rStar +
              ((k.val - (g_c - 1) : ℕ) : ℝ) * (((k.val - (g_c - 1) : ℕ) : ℝ) + 1) / 2 * M) = M := by ring
        rw [hval, abs_of_nonneg hM]
    · -- k.val < g_c - 1
      by_cases hk_cross : k.val + 1 = g_c - 1
      · -- Crossing treatment boundary: k = g_c - 2, k+1 = g_c - 1, k+2 = g_c (secondDiff = M)
        have h2 : ¬ k.val + 2 ≤ g_c - 1 := by omega
        have h1 : k.val + 1 ≤ g_c - 1 := by omega
        have h0 : k.val ≤ g_c - 1 := by omega
        have hj1 : g_c - 1 - (k.val + 1) = 0 := by omega
        have hj0 : g_c - 1 - k.val = 1 := by omega
        have ha : k.val + 2 - (g_c - 1) = 1 := by omega
        simp only [h2, h1, h0, hj1, hj0, Nat.zero_le, hr1, ↓reduceIte, ha, Nat.cast_zero, Nat.cast_one]
        have hval : (eps + 1 * rampObj eps M rStar + 1 * (1 + 1) / 2 * M) -
            2 * (eps - 0 * rampObj eps M rStar + 0 * (0 - 1) / 2 * M) +
            (eps - 1 * rampObj eps M rStar + 1 * (1 - 1) / 2 * M) = M := by ring
        rw [hval, abs_of_nonneg hM]
      · -- All three points k, k+1, k+2 ≤ g_c - 1 (entirely inside pre-period)
        have h2 : k.val + 2 ≤ g_c - 1 := by omega
        have h1 : k.val + 1 ≤ g_c - 1 := by omega
        have h0 : k.val ≤ g_c - 1 := by omega
        simp only [h2, h1, h0, ↓reduceIte]
        set j2 := g_c - 1 - (k.val + 2)
        have hj1 : g_c - 1 - (k.val + 1) = j2 + 1 := by omega
        have hj0 : g_c - 1 - k.val = j2 + 2 := by omega
        by_cases h_in : j2 + 2 ≤ rStar
        · -- All three points inside the quadratic ramp: secondDiff = M
          have h_in1 : j2 + 1 ≤ rStar := by omega
          have h_in2 : j2 ≤ rStar := by omega
          simp only [hj1, hj0, h_in, h_in1, h_in2, ↓reduceIte]
          push_cast
          have hval :
              (eps - (j2 : ℝ) * rampObj eps M rStar + (j2 : ℝ) * ((j2 : ℝ) - 1) / 2 * M) -
              2 * (eps - ((j2 : ℝ) + 1) * rampObj eps M rStar + ((j2 : ℝ) + 1) * (((j2 : ℝ) + 1) - 1) / 2 * M) +
              (eps - ((j2 : ℝ) + 2) * rampObj eps M rStar + ((j2 : ℝ) + 2) * (((j2 : ℝ) + 2) - 1) / 2 * M) = M := by ring
          rw [hval, abs_of_nonneg hM]
        · by_cases h_kink : j2 + 1 = rStar
          · -- Exactly at the kink j = rStar (requires rStar < g_c - 1 since j2 + 2 ≤ g_c - 1)
            have hrlt : rStar < g_c - 1 := by omega
            have hnext := rampObj_le_next hr1 hrlt hmin
            have h_in1 : j2 + 1 ≤ rStar := by omega
            have h_in2 : j2 ≤ rStar := by omega
            have h_out0 : ¬ j2 + 2 ≤ rStar := by omega
            simp only [hj1, hj0, h_out0, h_in1, h_in2, ↓reduceIte]
            have hj2_cast : (j2 : ℝ) = (rStar : ℝ) - 1 := by
              have : j2 + 1 = rStar := h_kink
              have hc : (j2 : ℝ) + 1 = (rStar : ℝ) := by exact_mod_cast this
              linarith
            have hj1_cast : ((j2 + 1 : ℕ) : ℝ) = (rStar : ℝ) := by exact_mod_cast h_kink
            rw [hj1_cast, hat_rStar, hj2_cast]
            have hval :
                (eps - ((rStar : ℝ) - 1) * rampObj eps M rStar +
                  ((rStar : ℝ) - 1) * (((rStar : ℝ) - 1) - 1) / 2 * M) -
                2 * (-eps) + (-eps) =
                rampObj eps M rStar - ((rStar : ℝ) - 1) * M := by
              linarith [hat_rStar]
            rw [hval]
            exact abs_le.mpr ⟨by linarith, hnext⟩
          · -- Flat tail (-eps, -eps, -eps) or (-eps, -eps, -eps at j2=rStar): secondDiff = 0
            have h_out0 : ¬ j2 + 2 ≤ rStar := by omega
            have h_out1 : ¬ j2 + 1 ≤ rStar := by omega
            by_cases h_eq2 : j2 = rStar
            · rw [hj1, hj0, h_eq2]
              have h1 : ¬ rStar + 1 ≤ rStar := by omega
              have h2 : ¬ rStar + 2 ≤ rStar := by omega
              simp only [h1, h2, le_refl, ↓reduceIte, hat_rStar]
              have hval : (-eps) - 2 * (-eps) + (-eps) = 0 := by ring
              rw [hval, abs_zero]; exact hM
            · have h_out2 : ¬ j2 ≤ rStar := by omega
              simp only [hj1, hj0, h_out0, h_out1, h_out2, ↓reduceIte]
              have hval : (-eps) - 2 * (-eps) + (-eps) = 0 := by ring
              rw [hval, abs_zero]; exact hM

lemma csntRampCohort_pre_le_eps {T g_c rStar : ℕ} (hg : 2 ≤ g_c) (hgT : g_c < T)
    {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hr1 : 1 ≤ rStar) (hrg : rStar ≤ g_c - 1)
    (hmin : ∀ r : ℕ, 1 ≤ r → r ≤ g_c - 1 → rampObj eps M rStar ≤ rampObj eps M r)
    (t : Fin T) (ht : t.val < g_c) :
    csntRampCohort T g_c rStar eps M t ≤ eps :=
  (abs_le.mp ((csntRampCohort_inDelta hg hgT heps hM hr1 hrg hmin).pre_bound t ht)).2

lemma csntRampCohort_at_gm1 {T g_c rStar : ℕ} (hg : 2 ≤ g_c) (hgT : g_c < T) (eps M : ℝ) :
    csntRampCohort T g_c rStar eps M ⟨g_c - 1, by omega⟩ = eps := by
  unfold csntRampCohort
  simp

lemma csntRampCohort_at_gm2 {T g_c rStar : ℕ} (hg : 2 ≤ g_c) (hgT : g_c < T)
    (hr1 : 1 ≤ rStar) (eps M : ℝ) :
    csntRampCohort T g_c rStar eps M ⟨g_c - 2, by omega⟩ = eps - rampObj eps M rStar := by
  unfold csntRampCohort
  have hle : g_c - 2 ≤ g_c - 1 := by omega
  have hj : g_c - 1 - (g_c - 2) = 1 := by omega
  simp [hle, hj, hr1]

lemma csntRampCohort_post_d2 {T g_c rStar : ℕ} (hg : 2 ≤ g_c) (hgT : g_c < T)
    (hr1 : 1 ≤ rStar) (eps M : ℝ) (k : Fin (T - 2)) (hk : g_c ≤ k.val + 2) :
    secondDiff T (csntRampCohort T g_c rStar eps M) k = M := by
  unfold secondDiff csntRampCohort
  by_cases hge_post : g_c - 1 ≤ k.val
  · by_cases hk0 : k.val = g_c - 1
    · have h2 : ¬ k.val + 2 ≤ g_c - 1 := by omega
      have h1 : ¬ k.val + 1 ≤ g_c - 1 := by omega
      have h0 : k.val ≤ g_c - 1 := by omega
      have hj0 : g_c - 1 - k.val = 0 := by omega
      have ha : k.val + 2 - (g_c - 1) = 2 := by omega
      have hb : k.val + 1 - (g_c - 1) = 1 := by omega
      simp only [h2, h1, h0, hj0, Nat.zero_le, ↓reduceIte, ha, hb, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      ring
    · have h2 : ¬ k.val + 2 ≤ g_c - 1 := by omega
      have h1 : ¬ k.val + 1 ≤ g_c - 1 := by omega
      have h0 : ¬ k.val ≤ g_c - 1 := by omega
      have ha : ((k.val + 2 - (g_c - 1) : ℕ) : ℝ) = ((k.val - (g_c - 1) : ℕ) : ℝ) + 2 := by
        exact_mod_cast (show k.val + 2 - (g_c - 1) = k.val - (g_c - 1) + 2 by omega)
      have hb : ((k.val + 1 - (g_c - 1) : ℕ) : ℝ) = ((k.val - (g_c - 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k.val + 1 - (g_c - 1) = k.val - (g_c - 1) + 1 by omega)
      simp only [h2, h1, h0, ↓reduceIte, ha, hb]; ring
  · have hk_cross : k.val + 1 = g_c - 1 := by omega
    have h2 : ¬ k.val + 2 ≤ g_c - 1 := by omega
    have h1 : k.val + 1 ≤ g_c - 1 := by omega
    have h0 : k.val ≤ g_c - 1 := by omega
    have hj1 : g_c - 1 - (k.val + 1) = 0 := by omega
    have hj0 : g_c - 1 - k.val = 1 := by omega
    have ha : k.val + 2 - (g_c - 1) = 1 := by omega
    simp only [h2, h1, h0, hj1, hj0, Nat.zero_le, hr1, ↓reduceIte, ha, Nat.cast_zero, Nat.cast_one]
    ring

/-- Existence of a simultaneous feasible path `δ* ∈ Δ(ε, M)` attaining `WorstCaseBias(CS-NT)`
with `δ*_{c, t} ≤ ε = δ*_{c, g_c - 1}` for all pre-periods and `δ*_{c, g_c - 2} < ε` when `ε > 0`. -/
lemma exists_csnt_worstCase_witness (P : Panel) {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M) :
    ∃ δ : Path P,
      InDelta P eps M δ ∧
      bias P (weightsCSNT P) δ = worstCaseBias P (weightsCSNT P) eps M ∧
      (∀ c : Fin P.C, ∀ t : Fin P.T, t.val < P.g c → δ c.succ t ≤ eps) ∧
      (∀ c : Fin P.C, δ c.succ ⟨P.g c - 1, by have := P.hg_lt c; omega⟩ = eps) ∧
      (0 < eps → ∀ c : Fin P.C, δ c.succ ⟨P.g c - 2, by have := P.hg_lt c; omega⟩ < eps) := by
  have hr_ex : ∀ c : Fin P.C, ∃ r : ℕ, 1 ≤ r ∧ r ≤ P.g c - 1 ∧
      ∀ r' : ℕ, 1 ≤ r' → r' ≤ P.g c - 1 → rampObj eps M r ≤ rampObj eps M r' :=
    fun c => exists_optimal_ramp_r (P.hg_ge c) eps M
  choose rStar hr1 hrg hmin using hr_ex
  let δ : Path P := Fin.cases (fun _ => 0) (fun c => csntRampCohort P.T (P.g c) (rStar c) eps M)
  have hδ : InDelta P eps M δ := ⟨fun _ => rfl, fun c =>
    csntRampCohort_inDelta (P.hg_ge c) (P.hg_lt c) heps hM (hr1 c) (hrg c) (hmin c)⟩
  have hval_δ : bias P (weightsCSNT P) δ =
      ∑ c : Fin P.C,
        (qStar P c ⟨P.g c - 2, by have := P.hg_ge c; have := P.hg_lt c; omega⟩ *
            rampObj eps M (rStar c) +
         ∑ k : Fin (P.T - 2), qStar P c k * M) := by
    rw [bias_eq_sum_treated P (weightsCSNT P) hδ]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [weightsCSNT, Fin.cases_succ, δ]
    rw [cohortBias_csnt P c]
    rw [csntRampCohort_at_gm1 (P.hg_ge c) (P.hg_lt c),
        csntRampCohort_at_gm2 (P.hg_ge c) (P.hg_lt c) (hr1 c)]
    have hsub : eps - (eps - rampObj eps M (rStar c)) = rampObj eps M (rStar c) := by ring
    rw [hsub]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : P.g c ≤ k.val + 2
    · rw [csntRampCohort_post_d2 (P.hg_ge c) (P.hg_lt c) (hr1 c) eps M k hk]
    · simp [qStar, hk]
  have hupper : ∀ δ' : Path P, InDelta P eps M δ' →
      |bias P (weightsCSNT P) δ'| ≤ bias P (weightsCSNT P) δ := by
    intro δ' hδ'
    have hle_pos : ∀ δ'' : Path P, InDelta P eps M δ'' →
        bias P (weightsCSNT P) δ'' ≤ bias P (weightsCSNT P) δ := by
      intro δ'' hδ''
      rw [bias_eq_sum_treated P (weightsCSNT P) hδ'', hval_δ]
      refine Finset.sum_le_sum (fun c _ => ?_)
      simp only [weightsCSNT, Fin.cases_succ]
      rw [cohortBias_csnt P c]
      have hs : δ'' c.succ ⟨P.g c - 1, by have := P.hg_lt c; omega⟩ -
          δ'' c.succ ⟨P.g c - 2, by have := P.hg_lt c; omega⟩ ≤ rampObj eps M (rStar c) :=
        entering_slope_le (P.hg_ge c) (P.hg_lt c) (hδ''.cohort_in c) (rStar c) (hr1 c) (hrg c)
      have h1 := mul_le_mul_of_nonneg_left hs (qStar_nonneg P c ⟨P.g c - 2, by have := P.hg_ge c; have := P.hg_lt c; omega⟩)
      have h2 : ∑ k : Fin (P.T - 2), qStar P c k * secondDiff P.T (δ'' c.succ) k ≤
          ∑ k : Fin (P.T - 2), qStar P c k * M :=
        Finset.sum_le_sum (fun k _ =>
          mul_le_mul_of_nonneg_left ((abs_le.mp ((hδ''.cohort_in c).d2_bound k)).2) (qStar_nonneg P c k))
      linarith
    refine abs_le.mpr ⟨?_, hle_pos δ' hδ'⟩
    have hneg := hle_pos (fun c t => - δ' c t) hδ'.neg
    rw [bias_neg] at hneg
    linarith
  have hwcb : bias P (weightsCSNT P) δ = worstCaseBias P (weightsCSNT P) eps M := by
    apply le_antisymm
    · exact bias_le_worstCaseBias hδ
    · unfold worstCaseBias
      have hne : { b : ℝ | ∃ δ' : Path P, InDelta P eps M δ' ∧ b = |bias P (weightsCSNT P) δ'| }.Nonempty :=
        ⟨|bias P (weightsCSNT P) δ|, δ, hδ, rfl⟩
      refine csSup_le hne ?_
      rintro b ⟨δ', hδ', rfl⟩
      exact hupper δ' hδ'
  refine ⟨δ, hδ, hwcb, ?_, ?_, ?_⟩
  · intro c t ht
    exact csntRampCohort_pre_le_eps (P.hg_ge c) (P.hg_lt c) heps hM (hr1 c) (hrg c) (hmin c) t ht
  · intro c
    exact csntRampCohort_at_gm1 (P.hg_ge c) (P.hg_lt c) eps M
  · intro heps_pos c
    simp only [δ, Fin.cases_succ]
    rw [csntRampCohort_at_gm2 (P.hg_ge c) (P.hg_lt c) (hr1 c)]
    have hs_pos : 0 < rampObj eps M (rStar c) := by
      unfold rampObj
      have hrp : (0 : ℝ) < (rStar c : ℝ) := by exact_mod_cast (by have := hr1 c; omega : 0 < rStar c)
      have h1 : 0 < 2 * eps / (rStar c : ℝ) := div_pos (by linarith) hrp
      have h2 : 0 ≤ ((rStar c : ℝ) - 1) / 2 * M := by
        have hr1' : (1 : ℝ) ≤ (rStar c : ℝ) := by exact_mod_cast hr1 c
        exact mul_nonneg (by linarith) hM
      linarith
    linarith

/-- **Theorem 1(a) (Non-Positive Pre-Weight Dominance of `CS-NT`):**
For EVERY admissible estimator `W` with non-positive pre-treatment weights on treated cohorts
(`W_{c,t} ≤ 0` for `t < g_c`), `WorstCaseBias(CS-NT; ε, M) ≤ WorstCaseBias(W; ε, M)`. -/
theorem theorem1_nonpos_preweight_dominance {P : Panel} {W : Weights P}
    (hW : Admissible P W)
    (hnonpos : ∀ c : Fin P.C, ∀ t : Fin P.T, t.val < P.g c → W c.succ t ≤ 0)
    {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M) :
    worstCaseBias P (weightsCSNT P) eps M ≤ worstCaseBias P W eps M := by
  rcases exists_csnt_worstCase_witness P heps hM with ⟨δ, hδ, hwcb, hpre_le, hat_gm1, _⟩
  rw [← hwcb]
  refine le_trans ?_ (bias_le_worstCaseBias (W := W) hδ)
  rw [bias_eq_sum_treated P (weightsCSNT P) hδ, bias_eq_sum_treated P W hδ]
  refine Finset.sum_le_sum (fun c _ => ?_)
  have hsplit : ∀ w : Fin P.T → ℝ, cohortBias P.T w (δ c.succ) =
      (∑ t : Fin P.T, if t.val < P.g c then w t * δ c.succ t else 0) +
      (∑ t : Fin P.T, if P.g c ≤ t.val then w t * δ c.succ t else 0) := by
    intro w
    unfold cohortBias
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : t.val < P.g c
    · have h2 : ¬ P.g c ≤ t.val := not_le.mpr h
      simp [h, h2]
    · have h2 : P.g c ≤ t.val := le_of_not_gt h
      simp [h, h2]
  rw [hsplit (weightsCSNT P c.succ), hsplit (W c.succ)]
  have hpost_eq :
      (∑ t : Fin P.T, if P.g c ≤ t.val then weightsCSNT P c.succ t * δ c.succ t else 0) =
      (∑ t : Fin P.T, if P.g c ≤ t.val then W c.succ t * δ c.succ t else 0) := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : P.g c ≤ t.val
    · simp [h, (admissible_csnt P).att_unbiased c t h, hW.att_unbiased c t h]
    · simp [h]
  have hpre_csnt :
      (∑ t : Fin P.T, if t.val < P.g c then weightsCSNT P c.succ t * δ c.succ t else 0) =
      - P.cohortPostMass c * eps := by
    have hlt : P.g c - 1 < P.T := by have := P.hg_lt c; omega
    have hrew : ∀ t : Fin P.T,
        (if t.val < P.g c then weightsCSNT P c.succ t * δ c.succ t else 0) =
        (if t = ⟨P.g c - 1, hlt⟩ then - P.cohortPostMass c * eps else 0) := by
      intro t
      by_cases h1 : t = ⟨P.g c - 1, hlt⟩
      · subst h1
        have hlt' : P.g c - 1 < P.g c := by have := P.hg_ge c; omega
        have hng : ¬ P.g c ≤ P.g c - 1 := by omega
        simp [hlt', weightsCSNT, csntTreated, hng, hat_gm1 c]
      · have hne : t.val ≠ P.g c - 1 := fun h => h1 (Fin.ext h)
        by_cases hlt' : t.val < P.g c
        · have hng : ¬ P.g c ≤ t.val := not_le.mpr hlt'
          simp [h1, hlt', weightsCSNT, csntTreated, hng, hne]
        · simp [h1, hlt']
    simp_rw [hrew]; simp [Finset.sum_ite_eq']
  have hpre_W :
      - P.cohortPostMass c * eps ≤
      ∑ t : Fin P.T, if t.val < P.g c then W c.succ t * δ c.succ t else 0 := by
    calc - P.cohortPostMass c * eps
        = (∑ t : Fin P.T, if t.val < P.g c then W c.succ t else 0) * eps := by
            rw [hW.pre_sum_eq_neg_postMass c]
      _ = ∑ t : Fin P.T, (if t.val < P.g c then W c.succ t else 0) * eps := Finset.sum_mul _ _ _
      _ ≤ ∑ t : Fin P.T, if t.val < P.g c then W c.succ t * δ c.succ t else 0 := by
          refine Finset.sum_le_sum (fun t _ => ?_)
          by_cases ht : t.val < P.g c
          · simp only [ht, ↓reduceIte]
            exact mul_le_mul_of_nonpos_left (hpre_le c t ht) (hnonpos c t ht)
          · simp [ht]
  linarith

/-- Explicit uniform-pre-weight BJS matrix for single-treated-cohort panels (`C = 1`). -/
def weightsBJS_C1 (P : Panel) (hC1 : P.C = 1) : Weights P :=
  let c0 : Fin P.C := ⟨0, by omega⟩
  Fin.cases
    (fun t => -(if P.g c0 ≤ t.val then P.targetWeight c0.succ t
                else - P.cohortPostMass c0 / (P.g c0 : ℝ)))
    (fun c t => if P.g c ≤ t.val then P.targetWeight c.succ t
                else - P.cohortPostMass c / (P.g c : ℝ))

/-- At `C = 1`, `weightsBJS_C1` satisfies the BJS normal equations (`IsBJS`), hence by
`IsBJS.unique`, EVERY BJS estimator on a `C = 1` panel has uniform pre-weights `-v_{1,•} / g₁`. -/
lemma isBJS_weightsBJS_C1 (P : Panel) (hC1 : P.C = 1) : IsBJS P (weightsBJS_C1 P hC1) := by
  let c0 : Fin P.C := ⟨0, by omega⟩
  have hc_eq : ∀ c : Fin P.C, c = c0 := fun c => Fin.ext (by omega)
  have hg_pos : (0 : ℝ) < (P.g c0 : ℝ) := by exact_mod_cast (by have := P.hg_ge c0; omega : 0 < P.g c0)
  have hg_ne : (P.g c0 : ℝ) ≠ 0 := ne_of_gt hg_pos
  have hsum_c0 : ∑ t : Fin P.T, weightsBJS_C1 P hC1 c0.succ t = 0 := by
    simp only [weightsBJS_C1, Fin.cases_succ]
    have hsplit :
        ∑ t : Fin P.T, (if P.g c0 ≤ t.val then P.targetWeight c0.succ t
                        else - P.cohortPostMass c0 / (P.g c0 : ℝ)) =
        (∑ t : Fin P.T, if P.g c0 ≤ t.val then P.targetWeight c0.succ t else 0) +
        (∑ t : Fin P.T, if t.val < P.g c0 then - P.cohortPostMass c0 / (P.g c0 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases h : P.g c0 ≤ t.val
      · have h2 : ¬ t.val < P.g c0 := not_lt.mpr h
        simp [h, h2]
      · have h2 : t.val < P.g c0 := lt_of_not_ge h
        simp [h, h2]
    rw [hsplit]
    have hpost : (∑ t : Fin P.T, if P.g c0 ≤ t.val then P.targetWeight c0.succ t else 0) =
        P.cohortPostMass c0 := by
      unfold Panel.cohortPostMass
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases h : P.g c0 ≤ t.val <;> simp [Panel.targetWeight_succ, h]
    have hcard : (Finset.univ.filter (fun t : Fin P.T => t.val < P.g c0)).card = P.g c0 := by
      have hbij : Finset.card (Finset.univ.filter (fun t : Fin P.T => t.val < P.g c0)) =
          Finset.card (Finset.univ : Finset (Fin (P.g c0))) := by
        refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.val, lt_trans b.isLt (P.hg_lt c0)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
      rw [hbij, Finset.card_fin]
    have hpre :
        (∑ t : Fin P.T, if t.val < P.g c0 then - P.cohortPostMass c0 / (P.g c0 : ℝ) else 0) =
        - P.cohortPostMass c0 := by
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hg_ne]
    linarith
  have hadm : Admissible P (weightsBJS_C1 P hC1) := {
    att_unbiased := fun c t hge => by simp [weightsBJS_C1, hge]
    cohort_fe := by
      intro c
      refine Fin.cases ?_ ?_ c
      · simp only [weightsBJS_C1, Fin.cases_zero, Finset.sum_neg_distrib]
        have heq : (∑ t : Fin P.T, if P.g c0 ≤ t.val then P.targetWeight c0.succ t
                    else - P.cohortPostMass c0 / (P.g c0 : ℝ)) = 0 := by
          simpa [weightsBJS_C1] using hsum_c0
        linarith
      · intro c'; rw [hc_eq c']; exact hsum_c0
    time_fe := by
      intro t
      rw [Fin.sum_univ_succ]
      have h1 : ∑ c : Fin P.C, weightsBJS_C1 P hC1 c.succ t = weightsBJS_C1 P hC1 c0.succ t := by
        rw [Finset.sum_eq_single c0]
        · intro b _ hb; exact absurd (hc_eq b) hb
        · intro h; exact absurd (Finset.mem_univ c0) h
      rw [h1]
      dsimp only [weightsBJS_C1, c0]
      simp only [Fin.cases_zero, Fin.cases_succ, neg_add_cancel]
  }
  refine ⟨hadm, ?_⟩
  let μ : Fin (P.C + 1) → ℝ :=
    Fin.cases (- P.cohortPostMass c0 / ((P.g c0 : ℝ) * P.p 0))
              (fun _ => P.cohortPostMass c0 / ((P.g c0 : ℝ) * P.p c0.succ))
  let γ : Fin P.T → ℝ :=
    fun t => if P.g c0 ≤ t.val then P.targetWeight c0.succ t / P.p 0 - μ 0 else 0
  refine ⟨μ, γ, ?_⟩
  intro c t hnt
  have hp0 : P.p 0 ≠ 0 := ne_of_gt (P.hp_pos 0)
  have hp1 : P.p c0.succ ≠ 0 := ne_of_gt (P.hp_pos c0.succ)
  refine Fin.cases ?_ ?_ c hnt
  · intro _
    by_cases ht : P.g c0 ≤ t.val
    · dsimp only [weightsBJS_C1, μ, γ, c0] at ht ⊢
      simp only [Fin.cases_zero, ht, ↓reduceIte]
      field_simp [hp0]
      ring
    · dsimp only [weightsBJS_C1, μ, γ, c0] at ht ⊢
      simp only [Fin.cases_zero, ht, ↓reduceIte]
      field_simp [hp0, hg_ne]
      ring
  · intro c' hnt'
    rw [hc_eq c'] at hnt' ⊢
    have hng : ¬ P.g c0 ≤ t.val := hnt'
    simp only [weightsBJS_C1, Fin.cases_succ, hng, ↓reduceIte, μ, γ]
    field_simp [hp1, hg_ne]
    ring

/-- **Theorem 1(b) (Strict `C = 1` Dominance of `CS-NT` Over `BJS`):**
On every single-treated-cohort panel (`C = 1`), for all `ε > 0` and `M ≥ 0`,
`WorstCaseBias(CS-NT; ε, M) < WorstCaseBias(BJS; ε, M)`. -/
theorem theorem1_c1_bjs_strict {P : Panel} (hC1 : P.C = 1) {W_bjs : Weights P}
    (hBJS : IsBJS P W_bjs) {eps M : ℝ} (heps : 0 < eps) (hM : 0 ≤ M) :
    worstCaseBias P (weightsCSNT P) eps M < worstCaseBias P W_bjs eps M := by
  have hEq : W_bjs = weightsBJS_C1 P hC1 := hBJS.unique (isBJS_weightsBJS_C1 P hC1)
  subst hEq
  let c0 : Fin P.C := ⟨0, by omega⟩
  have hc_eq : ∀ c : Fin P.C, c = c0 := fun c => Fin.ext (by omega)
  rcases exists_csnt_worstCase_witness P (le_of_lt heps) hM with ⟨δ, hδ, hwcb, hpre_le, hat_gm1, hat_gm2⟩
  rw [← hwcb]
  refine lt_of_lt_of_le ?_ (bias_le_worstCaseBias (W := weightsBJS_C1 P hC1) hδ)
  rw [bias_eq_sum_treated P (weightsCSNT P) hδ, bias_eq_sum_treated P (weightsBJS_C1 P hC1) hδ]
  have hsum1 : ∀ f : Fin P.C → ℝ, ∑ c : Fin P.C, f c = f c0 := by
    intro f
    rw [Finset.sum_eq_single c0]
    · intro b _ hb; exact absurd (hc_eq b) hb
    · intro h; exact absurd (Finset.mem_univ c0) h
  rw [hsum1, hsum1]
  have hsplit : ∀ w : Fin P.T → ℝ, cohortBias P.T w (δ c0.succ) =
      (∑ t : Fin P.T, if t.val < P.g c0 then w t * δ c0.succ t else 0) +
      (∑ t : Fin P.T, if P.g c0 ≤ t.val then w t * δ c0.succ t else 0) := by
    intro w
    unfold cohortBias
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : t.val < P.g c0
    · have h2 : ¬ P.g c0 ≤ t.val := not_le.mpr h
      simp [h, h2]
    · have h2 : P.g c0 ≤ t.val := le_of_not_gt h
      simp [h, h2]
  rw [hsplit (weightsCSNT P c0.succ), hsplit (weightsBJS_C1 P hC1 c0.succ)]
  have hpost_eq :
      (∑ t : Fin P.T, if P.g c0 ≤ t.val then weightsCSNT P c0.succ t * δ c0.succ t else 0) =
      (∑ t : Fin P.T, if P.g c0 ≤ t.val then weightsBJS_C1 P hC1 c0.succ t * δ c0.succ t else 0) := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : P.g c0 ≤ t.val
    · simp [h, (admissible_csnt P).att_unbiased c0 t h, (isBJS_weightsBJS_C1 P hC1).admissible.att_unbiased c0 t h]
    · simp [h]
  have hpre_csnt :
      (∑ t : Fin P.T, if t.val < P.g c0 then weightsCSNT P c0.succ t * δ c0.succ t else 0) =
      - P.cohortPostMass c0 * eps := by
    have hlt : P.g c0 - 1 < P.T := by have := P.hg_lt c0; omega
    have hrew : ∀ t : Fin P.T,
        (if t.val < P.g c0 then weightsCSNT P c0.succ t * δ c0.succ t else 0) =
        (if t = ⟨P.g c0 - 1, hlt⟩ then - P.cohortPostMass c0 * eps else 0) := by
      intro t
      by_cases h1 : t = ⟨P.g c0 - 1, hlt⟩
      · subst h1
        have hlt' : P.g c0 - 1 < P.g c0 := by have := P.hg_ge c0; omega
        have hng : ¬ P.g c0 ≤ P.g c0 - 1 := by omega
        simp [hlt', weightsCSNT, csntTreated, hng, hat_gm1 c0]
      · have hne : t.val ≠ P.g c0 - 1 := fun h => h1 (Fin.ext h)
        by_cases hlt' : t.val < P.g c0
        · have hng : ¬ P.g c0 ≤ t.val := not_le.mpr hlt'
          simp [h1, hlt', weightsCSNT, csntTreated, hng, hne]
        · simp [h1, hlt']
    simp_rw [hrew]; simp [Finset.sum_ite_eq']
  have hpre_bjs_strict :
      - P.cohortPostMass c0 * eps <
      ∑ t : Fin P.T, if t.val < P.g c0 then weightsBJS_C1 P hC1 c0.succ t * δ c0.succ t else 0 := by
    have hrew : - P.cohortPostMass c0 * eps =
        ∑ t : Fin P.T, (if t.val < P.g c0 then weightsBJS_C1 P hC1 c0.succ t else 0) * eps := by
      rw [← Finset.sum_mul, (isBJS_weightsBJS_C1 P hC1).admissible.pre_sum_eq_neg_postMass c0]
    rw [hrew]
    have hg_pos : (0 : ℝ) < (P.g c0 : ℝ) := by exact_mod_cast (by have := P.hg_ge c0; omega : 0 < P.g c0)
    have hneg_w : - P.cohortPostMass c0 / (P.g c0 : ℝ) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (P.cohortPostMass_pos c0)) hg_pos
    refine Finset.sum_lt_sum (fun t _ => ?_) ⟨⟨P.g c0 - 2, by have := P.hg_lt c0; omega⟩, Finset.mem_univ _, ?_⟩
    · by_cases ht : t.val < P.g c0
      · have hng : ¬ P.g c0 ≤ t.val := not_le.mpr ht
        simp only [ht, ↓reduceIte, weightsBJS_C1, Fin.cases_succ, hng]
        exact mul_le_mul_of_nonpos_left (hpre_le c0 t ht) (le_of_lt hneg_w)
      · simp [ht]
    · have ht : P.g c0 - 2 < P.g c0 := by have := P.hg_ge c0; omega
      have hng : ¬ P.g c0 ≤ P.g c0 - 2 := not_le.mpr ht
      simp only [ht, ↓reduceIte, weightsBJS_C1, Fin.cases_succ, hng]
      exact mul_lt_mul_of_neg_left (hat_gm2 heps c0) hneg_w
  linarith

/-! ### Part 4: Canonical Quadratic Dual Formula (for Exact-Rational Counterexamples) -/

/-- Canonical two-point pre-period dual `u_α`: `-α` at `t = 0`, `+α` at `t = g_c - 1`, `0` elsewhere. -/
def canonicalDualU (T g_c : ℕ) (α : ℝ) (t : Fin T) : ℝ :=
  if t.val = 0 then -α else if t.val = g_c - 1 then α else 0

/-- Canonical `q` vector for a zero-sum weight `w`: `backwardDoubleSum T (w - u_α)`. -/
def canonicalDualQ (T g_c : ℕ) (w : Fin T → ℝ) (α : ℝ) : Fin (T - 2) → ℝ :=
  backwardDoubleSum T (fun t => w t - canonicalDualU T g_c α t)

lemma canonicalDual_reconstruct {T g_c : ℕ} (hT : 3 ≤ T) (hg : 2 ≤ g_c) (hgT : g_c < T)
    (w : Fin T → ℝ) (hsum0 : ∑ t : Fin T, w t = 0)
    (α : ℝ) (hα : α = (∑ t : Fin T, (t.val : ℝ) * w t) / ((g_c - 1 : ℕ) : ℝ)) :
    ∀ t : Fin T, w t = canonicalDualU T g_c α t + d2Transpose T (canonicalDualQ T g_c w α) t := by
  have hg1_pos : (0 : ℝ) < ((g_c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g_c - 1)
  have hg1_ne : ((g_c - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hg1_pos
  have hsum_u0 : ∑ t : Fin T, canonicalDualU T g_c α t = 0 := by
    have hrew : ∀ t : Fin T, canonicalDualU T g_c α t =
        (if t = ⟨0, by omega⟩ then -α else 0) + (if t = ⟨g_c - 1, by omega⟩ then α else 0) := by
      intro t
      unfold canonicalDualU
      have h0 : (t.val = 0) ↔ (t = ⟨0, by omega⟩) :=
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have h1 : (t.val = g_c - 1) ↔ (t = ⟨g_c - 1, by omega⟩) :=
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      by_cases ht0 : t = ⟨0, by omega⟩
      · subst ht0
        have hne : (0 : ℕ) ≠ g_c - 1 := by omega
        have hnef : (⟨0, by omega⟩ : Fin T) ≠ ⟨g_c - 1, by omega⟩ := fun h => hne (congrArg Fin.val h)
        simp [hnef]
      · have hne0 : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
        simp [hne0, h1, ht0]
    rw [Finset.sum_congr rfl (fun t _ => hrew t), Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hsum_u1 : ∑ t : Fin T, (t.val : ℝ) * canonicalDualU T g_c α t =
      ((g_c - 1 : ℕ) : ℝ) * α := by
    have hrew : ∀ t : Fin T, (t.val : ℝ) * canonicalDualU T g_c α t =
        if t = ⟨g_c - 1, by omega⟩ then ((g_c - 1 : ℕ) : ℝ) * α else 0 := by
      intro t
      unfold canonicalDualU
      by_cases ht1 : t = ⟨g_c - 1, by omega⟩
      · subst ht1
        have hne : g_c - 1 ≠ 0 := by omega
        simp [hne]
      · have hne1 : t.val ≠ g_c - 1 := fun h => ht1 (Fin.ext h)
        by_cases ht0 : t.val = 0
        · simp [ht1, ht0]
        · simp [ht1, ht0, hne1]
    simp_rw [hrew]; simp [Finset.sum_ite_eq']
  have hrem0 : ∑ t : Fin T, (w t - canonicalDualU T g_c α t) = 0 := by
    rw [Finset.sum_sub_distrib, hsum0, hsum_u0, sub_self]
  have hrem1 : ∑ t : Fin T, (t.val : ℝ) * (w t - canonicalDualU T g_c α t) = 0 := by
    have hrew : ∑ t : Fin T, (t.val : ℝ) * (w t - canonicalDualU T g_c α t) =
        (∑ t : Fin T, (t.val : ℝ) * w t) - (∑ t : Fin T, (t.val : ℝ) * canonicalDualU T g_c α t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [hrew, hsum_u1, hα]
    field_simp [hg1_ne]
    ring
  have hall := d2Transpose_backwardDoubleSum_eq_all hT (fun t => w t - canonicalDualU T g_c α t) hrem0 hrem1
  intro t
  have ht := hall t
  unfold canonicalDualQ
  linarith

/-- Pure quadratic primal witness `δ(t) = -ε + (2ε/(g_c - 1) - (g_c - 2)M/2) t + (M/2) t(t-1)`. -/
def pureQuadCohort (T g_c : ℕ) (eps M : ℝ) (t : Fin T) : ℝ :=
  -eps + (2 * eps / ((g_c - 1 : ℕ) : ℝ) - ((g_c - 2 : ℕ) : ℝ) * M / 2) * (t.val : ℝ) +
    (M / 2) * (t.val : ℝ) * ((t.val : ℝ) - 1)

lemma pureQuadCohort_inDelta {T g_c : ℕ} (hg : 2 ≤ g_c) {eps M : ℝ}
    (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hmono : M * (((g_c - 1 : ℕ) : ℝ) * ((g_c - 2 : ℕ) : ℝ)) ≤ 4 * eps) :
    InDeltaCohort T g_c eps M (pureQuadCohort T g_c eps M) where
  pre_bound := by
    intro t ht
    unfold pureQuadCohort
    have hg1_pos : (0 : ℝ) < ((g_c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g_c - 1)
    have hg1_ne : ((g_c - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hg1_pos
    have ht_le : (t.val : ℝ) ≤ ((g_c - 1 : ℕ) : ℝ) := by exact_mod_cast (show t.val ≤ g_c - 1 by omega)
    have ht_nn : (0 : ℝ) ≤ (t.val : ℝ) := Nat.cast_nonneg t.val
    have hslope_nn : 0 ≤ 2 * eps / ((g_c - 1 : ℕ) : ℝ) - ((g_c - 2 : ℕ) : ℝ) * M / 2 := by
      have hdiv : ((g_c - 2 : ℕ) : ℝ) * M / 2 ≤ 2 * eps / ((g_c - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hg1_pos]
        linarith
      linarith
    have hlow : -eps ≤ -eps + (2 * eps / ((g_c - 1 : ℕ) : ℝ) - ((g_c - 2 : ℕ) : ℝ) * M / 2) * (t.val : ℝ) +
        M / 2 * (t.val : ℝ) * ((t.val : ℝ) - 1) := by
      by_cases ht0 : t.val = 0
      · simp [ht0]
      · have ht1 : (1 : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast (show 1 ≤ t.val by omega)
        have h1 : 0 ≤ (2 * eps / ((g_c - 1 : ℕ) : ℝ) - ((g_c - 2 : ℕ) : ℝ) * M / 2) * (t.val : ℝ) :=
          mul_nonneg hslope_nn ht_nn
        have h2 : 0 ≤ M / 2 * (t.val : ℝ) * ((t.val : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (by linarith) ht_nn) (by linarith)
        linarith
    have hup : -eps + (2 * eps / ((g_c - 1 : ℕ) : ℝ) - ((g_c - 2 : ℕ) : ℝ) * M / 2) * (t.val : ℝ) +
        M / 2 * (t.val : ℝ) * ((t.val : ℝ) - 1) ≤ eps := by
      have hcast2 : ((g_c - 2 : ℕ) : ℝ) = ((g_c - 1 : ℕ) : ℝ) - 1 := by
        have : g_c - 2 + 1 = g_c - 1 := by omega
        have hc : ((g_c - 2 : ℕ) : ℝ) + 1 = ((g_c - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hdiff :
          eps - (-eps + (2 * eps / ((g_c - 1 : ℕ) : ℝ) - ((g_c - 2 : ℕ) : ℝ) * M / 2) * (t.val : ℝ) +
            M / 2 * (t.val : ℝ) * ((t.val : ℝ) - 1)) =
          (((g_c - 1 : ℕ) : ℝ) - (t.val : ℝ)) *
            (2 * eps / ((g_c - 1 : ℕ) : ℝ) + (t.val : ℝ) * M / 2) := by
        rw [hcast2]; field_simp [hg1_ne]; ring
      have h1 : 0 ≤ ((g_c - 1 : ℕ) : ℝ) - (t.val : ℝ) := by linarith
      have h2 : 0 ≤ 2 * eps / ((g_c - 1 : ℕ) : ℝ) + (t.val : ℝ) * M / 2 :=
        add_nonneg (div_nonneg (by linarith) (le_of_lt hg1_pos)) (by nlinarith)
      linarith [mul_nonneg h1 h2]
    exact abs_le.mpr ⟨hlow, hup⟩
  d2_bound := by
    intro k
    unfold secondDiff pureQuadCohort
    have hval :
        (-eps + (2 * eps / ((g_c - 1 : ℕ) : ℝ) - ((g_c - 2 : ℕ) : ℝ) * M / 2) * ((k.val + 2 : ℕ) : ℝ) +
          M / 2 * ((k.val + 2 : ℕ) : ℝ) * (((k.val + 2 : ℕ) : ℝ) - 1)) -
        2 * (-eps + (2 * eps / ((g_c - 1 : ℕ) : ℝ) - ((g_c - 2 : ℕ) : ℝ) * M / 2) * ((k.val + 1 : ℕ) : ℝ) +
          M / 2 * ((k.val + 1 : ℕ) : ℝ) * (((k.val + 1 : ℕ) : ℝ) - 1)) +
        (-eps + (2 * eps / ((g_c - 1 : ℕ) : ℝ) - ((g_c - 2 : ℕ) : ℝ) * M / 2) * (k.val : ℝ) +
          M / 2 * (k.val : ℝ) * ((k.val : ℝ) - 1)) = M := by
      push_cast; ring
    rw [hval, abs_of_nonneg hM]

lemma secondDiff_pureQuadCohort (T g_c : ℕ) (eps M : ℝ) (k : Fin (T - 2)) :
    secondDiff T (pureQuadCohort T g_c eps M) k = M := by
  unfold secondDiff pureQuadCohort
  push_cast; ring

/-- **Exact Closed-Form Bias Under Non-Negative Canonical Duals:**
If `W` is admissible and for every treated cohort `c`, `α_c ≥ 0`, `canonicalDualQ ≥ 0`,
and `M * (g_c - 1)(g_c - 2) ≤ 4ε`, then `worstCaseBias P W eps M` equals the exact
closed-form moment expression `∑_c ((2ε/(g_c - 1) - (g_c - 2)M/2) ∑ t w_{c,t} + (M/2) ∑ t(t-1) w_{c,t})`. -/
theorem worstCaseBias_eq_canonical_quadratic {P : Panel} {W : Weights P} (hW : Admissible P W)
    {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (α : Fin P.C → ℝ)
    (hα : ∀ c : Fin P.C, α c = (∑ t : Fin P.T, (t.val : ℝ) * W c.succ t) / ((P.g c - 1 : ℕ) : ℝ))
    (hα_nn : ∀ c : Fin P.C, 0 ≤ α c)
    (hq_nn : ∀ c : Fin P.C, ∀ k : Fin (P.T - 2), 0 ≤ canonicalDualQ P.T (P.g c) (W c.succ) (α c) k)
    (hmono : ∀ c : Fin P.C, M * (((P.g c - 1 : ℕ) : ℝ) * ((P.g c - 2 : ℕ) : ℝ)) ≤ 4 * eps) :
    worstCaseBias P W eps M =
      ∑ c : Fin P.C,
        ((2 * eps / ((P.g c - 1 : ℕ) : ℝ) - ((P.g c - 2 : ℕ) : ℝ) * M / 2) *
            (∑ t : Fin P.T, (t.val : ℝ) * W c.succ t) +
         (M / 2) * (∑ t : Fin P.T, (t.val : ℝ) * ((t.val : ℝ) - 1) * W c.succ t)) := by
  let u : Fin P.C → Fin P.T → ℝ := fun c => canonicalDualU P.T (P.g c) (α c)
  let q : Fin P.C → Fin (P.T - 2) → ℝ := fun c => canonicalDualQ P.T (P.g c) (W c.succ) (α c)
  let δ : Path P := Fin.cases (fun _ => 0) (fun c => pureQuadCohort P.T (P.g c) eps M)
  have hδ : InDelta P eps M δ := ⟨fun _ => rfl, fun c =>
    pureQuadCohort_inDelta (P.hg_ge c) heps hM (hmono c)⟩
  have hu_supp : ∀ c : Fin P.C, ∀ t : Fin P.T, P.g c ≤ t.val → u c t = 0 := by
    intro c t ht
    unfold u canonicalDualU
    have h0 : t.val ≠ 0 := by have := P.hg_ge c; omega
    have h1 : t.val ≠ P.g c - 1 := by have := P.hg_ge c; omega
    simp [h0, h1]
  have hdual : ∀ c : Fin P.C, ∀ t : Fin P.T, W c.succ t = u c t + d2Transpose P.T (q c) t :=
    fun c => canonicalDual_reconstruct P.hT (P.hg_ge c) (P.hg_lt c) (W c.succ) (hW.cohort_fe c.succ) (α c) (hα c)
  have hprimal_eq_dual : ∀ c : Fin P.C,
      cohortBias P.T (W c.succ) (δ c.succ) =
        eps * (∑ t : Fin P.T, |u c t|) + M * (∑ k : Fin (P.T - 2), |q c k|) := by
    intro c
    have h1 : cohortBias P.T (W c.succ) (δ c.succ) =
        (∑ t : Fin P.T, u c t * δ c.succ t) + (∑ k : Fin (P.T - 2), q c k * secondDiff P.T (δ c.succ) k) := by
      unfold cohortBias
      have hs : ∑ t : Fin P.T, W c.succ t * δ c.succ t =
          (∑ t : Fin P.T, u c t * δ c.succ t) + (∑ t : Fin P.T, d2Transpose P.T (q c) t * δ c.succ t) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => by rw [hdual c t]; ring)
      rw [hs, sum_d2Transpose_mul]
    rw [h1]
    have hg2 := P.hg_ge c
    have hgT := P.hg_lt c
    have hg1_pos : (0 : ℝ) < ((P.g c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P.g c - 1)
    have hg1_ne : ((P.g c - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hg1_pos
    have hδ0 : δ c.succ ⟨0, by omega⟩ = -eps := by simp [δ, pureQuadCohort]
    have hδ1 : δ c.succ ⟨P.g c - 1, by omega⟩ = eps := by
      simp only [δ, Fin.cases_succ, pureQuadCohort]
      have hcast2 : ((P.g c - 2 : ℕ) : ℝ) = ((P.g c - 1 : ℕ) : ℝ) - 1 := by
        have : P.g c - 2 + 1 = P.g c - 1 := by omega
        have hc : ((P.g c - 2 : ℕ) : ℝ) + 1 = ((P.g c - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [hcast2]; field_simp [hg1_ne]; ring
    have hpart1 : ∑ t : Fin P.T, u c t * δ c.succ t = 2 * eps * α c := by
      have hrew : ∀ t : Fin P.T, u c t * δ c.succ t =
          (if t = ⟨0, by omega⟩ then (-α c) * (-eps) else 0) +
          (if t = ⟨P.g c - 1, by omega⟩ then α c * eps else 0) := by
        intro t
        unfold u canonicalDualU
        by_cases ht0 : t = ⟨0, by omega⟩
        · subst ht0
          have hne : (0 : ℕ) ≠ P.g c - 1 := by omega
          have hnef : (⟨0, by omega⟩ : Fin P.T) ≠ ⟨P.g c - 1, by omega⟩ := fun h => hne (congrArg Fin.val h)
          simp [hnef, hδ0]
        · by_cases ht1 : t = ⟨P.g c - 1, by omega⟩
          · subst ht1
            have hne : P.g c - 1 ≠ 0 := by omega
            simp [ht0, hne, hδ1]
          · have hne0 : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
            have hne1 : t.val ≠ P.g c - 1 := fun h => ht1 (Fin.ext h)
            simp [ht0, ht1, hne0, hne1]
      simp_rw [hrew, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hu_l1 : ∑ t : Fin P.T, |u c t| = 2 * α c := by
      have hrew : ∀ t : Fin P.T, |u c t| =
          (if t = ⟨0, by omega⟩ then α c else 0) +
          (if t = ⟨P.g c - 1, by omega⟩ then α c else 0) := by
        intro t
        unfold u canonicalDualU
        by_cases ht0 : t = ⟨0, by omega⟩
        · subst ht0
          have hne : (0 : ℕ) ≠ P.g c - 1 := by omega
          have hnef : (⟨0, by omega⟩ : Fin P.T) ≠ ⟨P.g c - 1, by omega⟩ := fun h => hne (congrArg Fin.val h)
          simp [hnef, abs_neg, abs_of_nonneg (hα_nn c)]
        · by_cases ht1 : t = ⟨P.g c - 1, by omega⟩
          · subst ht1
            have hne : P.g c - 1 ≠ 0 := by omega
            simp [ht0, hne, abs_of_nonneg (hα_nn c)]
          · have hne0 : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
            have hne1 : t.val ≠ P.g c - 1 := fun h => ht1 (Fin.ext h)
            simp [ht0, ht1, hne0, hne1]
      simp_rw [hrew, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hpart2 : ∑ k : Fin (P.T - 2), q c k * secondDiff P.T (δ c.succ) k =
        M * ∑ k : Fin (P.T - 2), |q c k| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [δ, Fin.cases_succ, secondDiff_pureQuadCohort]
      rw [abs_of_nonneg (hq_nn c k)]
      ring
    rw [hpart1, hu_l1, hpart2]; ring
  have hprimal_moments : ∀ c : Fin P.C,
      cohortBias P.T (W c.succ) (δ c.succ) =
        (2 * eps / ((P.g c - 1 : ℕ) : ℝ) - ((P.g c - 2 : ℕ) : ℝ) * M / 2) *
            (∑ t : Fin P.T, (t.val : ℝ) * W c.succ t) +
        (M / 2) * (∑ t : Fin P.T, (t.val : ℝ) * ((t.val : ℝ) - 1) * W c.succ t) := by
    intro c
    unfold cohortBias
    simp only [δ, Fin.cases_succ, pureQuadCohort]
    have hrew : ∀ t : Fin P.T,
        W c.succ t * (-eps + (2 * eps / ((P.g c - 1 : ℕ) : ℝ) - ((P.g c - 2 : ℕ) : ℝ) * M / 2) * (t.val : ℝ) +
          M / 2 * (t.val : ℝ) * ((t.val : ℝ) - 1)) =
        (-eps) * W c.succ t +
        (2 * eps / ((P.g c - 1 : ℕ) : ℝ) - ((P.g c - 2 : ℕ) : ℝ) * M / 2) * ((t.val : ℝ) * W c.succ t) +
        (M / 2) * ((t.val : ℝ) * ((t.val : ℝ) - 1) * W c.succ t) := fun t => by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hW.cohort_fe c.succ]
    ring
  have hbias_nn : 0 ≤ bias P W δ := by
    rw [bias_eq_sum_treated P W hδ]
    refine Finset.sum_nonneg (fun c _ => ?_)
    rw [hprimal_eq_dual c]
    exact add_nonneg
      (mul_nonneg heps (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
      (mul_nonneg hM (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  have hB_eq_dual :
      ∑ c : Fin P.C, (eps * (∑ t : Fin P.T, |u c t|) + M * (∑ k : Fin (P.T - 2), |q c k|)) =
      ∑ c : Fin P.C,
        ((2 * eps / ((P.g c - 1 : ℕ) : ℝ) - ((P.g c - 2 : ℕ) : ℝ) * M / 2) *
            (∑ t : Fin P.T, (t.val : ℝ) * W c.succ t) +
         (M / 2) * (∑ t : Fin P.T, (t.val : ℝ) * ((t.val : ℝ) - 1) * W c.succ t)) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← hprimal_eq_dual c, hprimal_moments c]
  have hB_eq_primal : |bias P W δ| =
      ∑ c : Fin P.C,
        ((2 * eps / ((P.g c - 1 : ℕ) : ℝ) - ((P.g c - 2 : ℕ) : ℝ) * M / 2) *
            (∑ t : Fin P.T, (t.val : ℝ) * W c.succ t) +
         (M / 2) * (∑ t : Fin P.T, (t.val : ℝ) * ((t.val : ℝ) - 1) * W c.succ t)) := by
    rw [abs_of_nonneg hbias_nn, bias_eq_sum_treated P W hδ]
    exact Finset.sum_congr rfl (fun c _ => hprimal_moments c)
  exact worstCaseBias_eq_of_primal_dual heps hM u q hu_supp hdual hB_eq_dual δ hδ hB_eq_primal

end

end EconConjectures.DiD
