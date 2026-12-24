import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# Campaign ECON-004: Core Definitions (`Defs.lean`)

Exact formalization of the balanced staggered-adoption panel model, overall ATT
target weights, admissible linear estimator class, BJS imputation normal equations,
pre-trend-bounded smoothness set `Δ(ε, M)`, and worst-case bias functional matching
`campaigns/econ_004_did_minimax/SPEC.md`.
-/

open scoped BigOperators

namespace EconConjectures.DiD

noncomputable section

/-- Balanced staggered-adoption panel `(T, C, g, p)` with 0-indexed time `t ∈ Fin T`,
never-treated cohort `0`, and `C ≥ 1` treated cohorts with `2 ≤ g_0 < ⋯ < g_{C-1} < T`. -/
structure Panel where
  T : ℕ
  C : ℕ
  hT : 3 ≤ T
  hC : 1 ≤ C
  g : Fin C → ℕ
  hg_ge : ∀ c : Fin C, 2 ≤ g c
  hg_lt : ∀ c : Fin C, g c < T
  hg_strict : StrictMono g
  p : Fin (C + 1) → ℝ
  hp_pos : ∀ c : Fin (C + 1), 0 < p c
  hp_sum : ∑ c : Fin (C + 1), p c = 1

namespace Panel

/-- Cell `(c, t)` is treated iff `c = c'.succ` and `g c' ≤ t`. -/
def isTreated (P : Panel) (c : Fin (P.C + 1)) (t : Fin P.T) : Prop :=
  Fin.cases False (fun c' => P.g c' ≤ t.val) c

instance (P : Panel) (c : Fin (P.C + 1)) (t : Fin P.T) : Decidable (P.isTreated c t) := by
  refine Fin.cases ?_ ?_ c
  · dsimp [isTreated]; infer_instance
  · intro c'; dsimp [isTreated]; infer_instance

/-- Total treated unit-period share mass `S₁ = ∑_{c} p_c (T - g_c)`. -/
def S1 (P : Panel) : ℝ :=
  ∑ c : Fin P.C, P.p c.succ * ((P.T - P.g c : ℕ) : ℝ)

lemma S1_pos (P : Panel) : 0 < P.S1 := by
  unfold S1
  have hne : (Finset.univ : Finset (Fin P.C)).Nonempty :=
    ⟨⟨0, P.hC⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun c _ => ?_) hne
  have hpos1 : 0 < P.p c.succ := P.hp_pos c.succ
  have hpos2 : (0 : ℝ) < ((P.T - P.g c : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (P.hg_lt c)
  exact mul_pos hpos1 hpos2

/-- Target overall post-treatment ATT weights `v_{c,t} = p_c / S₁` on `Ω₁`, `0` on `Ω₀`. -/
def targetWeight (P : Panel) (c : Fin (P.C + 1)) (t : Fin P.T) : ℝ :=
  Fin.cases 0 (fun c' => if P.g c' ≤ t.val then P.p c'.succ / P.S1 else 0) c

@[simp]
lemma targetWeight_zero (P : Panel) (t : Fin P.T) : P.targetWeight 0 t = 0 := rfl

@[simp]
lemma targetWeight_succ (P : Panel) (c : Fin P.C) (t : Fin P.T) :
    P.targetWeight c.succ t = if P.g c ≤ t.val then P.p c.succ / P.S1 else 0 := rfl

lemma targetWeight_nonneg (P : Panel) (c : Fin (P.C + 1)) (t : Fin P.T) :
    0 ≤ P.targetWeight c t := by
  refine Fin.cases ?_ ?_ c
  · simp
  · intro c'
    simp only [targetWeight_succ]
    split_ifs
    · exact div_nonneg (le_of_lt (P.hp_pos c'.succ)) (le_of_lt P.S1_pos)
    · exact le_rfl

/-- Total target weight on treated cohort `c`: `v_{c,•} = ∑_{t ≥ g_c} v_{c,t}`. -/
def cohortPostMass (P : Panel) (c : Fin P.C) : ℝ :=
  ∑ t : Fin P.T, P.targetWeight c.succ t

lemma cohortPostMass_pos (P : Panel) (c : Fin P.C) : 0 < P.cohortPostMass c := by
  unfold cohortPostMass
  have hmem : (⟨P.g c, P.hg_lt c⟩ : Fin P.T) ∈ (Finset.univ : Finset (Fin P.T)) := Finset.mem_univ _
  refine Finset.sum_pos' (fun t _ => P.targetWeight_nonneg c.succ t) ?_
  refine ⟨⟨P.g c, P.hg_lt c⟩, hmem, ?_⟩
  simp only [targetWeight_succ, le_refl, ↓reduceIte]
  exact div_pos (P.hp_pos c.succ) P.S1_pos

end Panel

/-- Estimator weight matrix `W_{c,t}`. -/
abbrev Weights (P : Panel) := Fin (P.C + 1) → Fin P.T → ℝ

/-- Parallel-trends violation path `δ_{c,t}`. -/
abbrev Path (P : Panel) := Fin (P.C + 1) → Fin P.T → ℝ

/-- Admissible linear estimator class `𝒲(𝒫)`: exact heterogeneous-ATT unbiasedness
plus cohort and time fixed-effects invariance. -/
structure Admissible (P : Panel) (W : Weights P) : Prop where
  att_unbiased : ∀ c : Fin P.C, ∀ t : Fin P.T, P.g c ≤ t.val → W c.succ t = P.targetWeight c.succ t
  cohort_fe : ∀ c : Fin (P.C + 1), ∑ t : Fin P.T, W c t = 0
  time_fe : ∀ t : Fin P.T, ∑ c : Fin (P.C + 1), W c t = 0

lemma Admissible.pre_sum_eq_neg_postMass {P : Panel} {W : Weights P} (hW : Admissible P W)
    (c : Fin P.C) :
    ∑ t : Fin P.T, (if t.val < P.g c then W c.succ t else 0) = - P.cohortPostMass c := by
  have hsplit :
      ∑ t : Fin P.T, W c.succ t =
        (∑ t : Fin P.T, if t.val < P.g c then W c.succ t else 0) +
        (∑ t : Fin P.T, if P.g c ≤ t.val then W c.succ t else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : t.val < P.g c
    · have h2 : ¬ P.g c ≤ t.val := not_le.mpr h
      simp [h, h2]
    · have h2 : P.g c ≤ t.val := le_of_not_gt h
      simp [h, h2]
  have hpost :
      (∑ t : Fin P.T, if P.g c ≤ t.val then W c.succ t else 0) = P.cohortPostMass c := by
    unfold Panel.cohortPostMass
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : P.g c ≤ t.val
    · simp [h, hW.att_unbiased c t h]
    · simp [h, Panel.targetWeight_succ]
  have h0 := hW.cohort_fe c.succ
  linarith

/-- Normalized variance under homoskedastic i.i.d. sampling errors: `∑_{c,t} W_{c,t}² / p_c`. -/
def variance (P : Panel) (W : Weights P) : ℝ :=
  ∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W c t) ^ 2 / P.p c

/-- Characterization of the Borusyak–Jaravel–Spiess (2024) imputation estimator via
its weighted TWFE normal equations (equivalently KKT conditions for `min Var(W)`). -/
structure IsBJS (P : Panel) (W : Weights P) : Prop where
  admissible : Admissible P W
  normal_eq :
    ∃ (μ : Fin (P.C + 1) → ℝ) (γ : Fin P.T → ℝ),
      ∀ c : Fin (P.C + 1), ∀ t : Fin P.T, ¬ P.isTreated c t →
        W c t = - P.p c * (μ c + γ t)

/-- Any `W` satisfying `IsBJS P W` minimizes `variance P` over `Admissible P`, with
strict inequality for any distinct `W' ≠ W`. -/
theorem IsBJS.variance_le {P : Panel} {W W' : Weights P}
    (hB : IsBJS P W) (hW' : Admissible P W') :
    variance P W ≤ variance P W' := by
  rcases hB.normal_eq with ⟨μ, γ, hnorm⟩
  have hdiff_zero_treated : ∀ c : Fin (P.C + 1), ∀ t : Fin P.T,
      P.isTreated c t → W' c t - W c t = 0 := by
    intro c t ht
    refine Fin.cases ?_ ?_ c ht
    · intro hF; exact False.elim hF
    · intro c' hge
      rw [hW'.att_unbiased c' t hge, hB.admissible.att_unbiased c' t hge, sub_self]
  have hcross :
      ∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W c t / P.p c) * (W' c t - W c t) = 0 := by
    have hrew :
        ∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W c t / P.p c) * (W' c t - W c t) =
          ∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (-(μ c + γ t)) * (W' c t - W c t) := by
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun t _ => ?_))
      by_cases ht : P.isTreated c t
      · rw [hdiff_zero_treated c t ht]; ring
      · rw [hnorm c t ht]
        have hp : P.p c ≠ 0 := ne_of_gt (P.hp_pos c)
        field_simp [hp]
    rw [hrew]
    have hsplit :
        (∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (-(μ c + γ t)) * (W' c t - W c t)) =
          -(∑ c : Fin (P.C + 1), μ c * ∑ t : Fin P.T, (W' c t - W c t)) -
           (∑ t : Fin P.T, γ t * ∑ c : Fin (P.C + 1), (W' c t - W c t)) := by
      have h1 : ∀ c : Fin (P.C + 1),
          ∑ t : Fin P.T, (-(μ c + γ t)) * (W' c t - W c t) =
            -(μ c * ∑ t : Fin P.T, (W' c t - W c t)) -
              ∑ t : Fin P.T, γ t * (W' c t - W c t) := by
        intro c
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun t _ => by ring)
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsplit]
    have hcf : ∀ c : Fin (P.C + 1), ∑ t : Fin P.T, (W' c t - W c t) = 0 := by
      intro c
      rw [Finset.sum_sub_distrib, hW'.cohort_fe c, hB.admissible.cohort_fe c, sub_self]
    have htf : ∀ t : Fin P.T, ∑ c : Fin (P.C + 1), (W' c t - W c t) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hW'.time_fe t, hB.admissible.time_fe t, sub_self]
    simp [hcf, htf]
  have hdiff_id :
      variance P W' - variance P W =
        (∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W' c t - W c t) ^ 2 / P.p c) +
        2 * (∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W c t / P.p c) * (W' c t - W c t)) := by
    unfold variance
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hp : P.p c ≠ 0 := ne_of_gt (P.hp_pos c)
    field_simp [hp]
    ring
  have hsq : 0 ≤ ∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W' c t - W c t) ^ 2 / P.p c :=
    Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun t _ =>
      div_nonneg (sq_nonneg _) (le_of_lt (P.hp_pos c))))
  linarith

/-- Uniqueness of the BJS imputation estimator (`IsBJS`). -/
theorem IsBJS.unique {P : Panel} {W₁ W₂ : Weights P}
    (h₁ : IsBJS P W₁) (h₂ : IsBJS P W₂) : W₁ = W₂ := by
  have hle1 : variance P W₁ ≤ variance P W₂ := h₁.variance_le h₂.admissible
  have hle2 : variance P W₂ ≤ variance P W₁ := h₂.variance_le h₁.admissible
  have heq : variance P W₁ = variance P W₂ := le_antisymm hle1 hle2
  rcases h₁.normal_eq with ⟨μ, γ, hnorm⟩
  have hdiff_zero_treated : ∀ c : Fin (P.C + 1), ∀ t : Fin P.T,
      P.isTreated c t → W₂ c t - W₁ c t = 0 := by
    intro c t ht
    refine Fin.cases ?_ ?_ c ht
    · intro hF; exact False.elim hF
    · intro c' hge
      rw [h₂.admissible.att_unbiased c' t hge, h₁.admissible.att_unbiased c' t hge, sub_self]
  have hcross :
      ∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W₁ c t / P.p c) * (W₂ c t - W₁ c t) = 0 := by
    have hrew :
        ∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W₁ c t / P.p c) * (W₂ c t - W₁ c t) =
          ∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (-(μ c + γ t)) * (W₂ c t - W₁ c t) := by
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun t _ => ?_))
      by_cases ht : P.isTreated c t
      · rw [hdiff_zero_treated c t ht]; ring
      · rw [hnorm c t ht]
        have hp : P.p c ≠ 0 := ne_of_gt (P.hp_pos c)
        field_simp [hp]
    rw [hrew]
    have hsplit :
        (∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (-(μ c + γ t)) * (W₂ c t - W₁ c t)) =
          -(∑ c : Fin (P.C + 1), μ c * ∑ t : Fin P.T, (W₂ c t - W₁ c t)) -
           (∑ t : Fin P.T, γ t * ∑ c : Fin (P.C + 1), (W₂ c t - W₁ c t)) := by
      have h1 : ∀ c : Fin (P.C + 1),
          ∑ t : Fin P.T, (-(μ c + γ t)) * (W₂ c t - W₁ c t) =
            -(μ c * ∑ t : Fin P.T, (W₂ c t - W₁ c t)) -
              ∑ t : Fin P.T, γ t * (W₂ c t - W₁ c t) := by
        intro c
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun t _ => by ring)
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsplit]
    have hcf : ∀ c : Fin (P.C + 1), ∑ t : Fin P.T, (W₂ c t - W₁ c t) = 0 := by
      intro c
      rw [Finset.sum_sub_distrib, h₂.admissible.cohort_fe c, h₁.admissible.cohort_fe c, sub_self]
    have htf : ∀ t : Fin P.T, ∑ c : Fin (P.C + 1), (W₂ c t - W₁ c t) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, h₂.admissible.time_fe t, h₁.admissible.time_fe t, sub_self]
    simp [hcf, htf]
  have hsum_sq_zero :
      ∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W₂ c t - W₁ c t) ^ 2 / P.p c = 0 := by
    have hdiff_id :
        variance P W₂ - variance P W₁ =
          (∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W₂ c t - W₁ c t) ^ 2 / P.p c) +
          2 * (∑ c : Fin (P.C + 1), ∑ t : Fin P.T, (W₁ c t / P.p c) * (W₂ c t - W₁ c t)) := by
      unfold variance
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hp : P.p c ≠ 0 := ne_of_gt (P.hp_pos c)
      field_simp [hp]
      ring
    linarith
  have hzero_outer :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Finset.sum_nonneg (fun t _ =>
      div_nonneg (sq_nonneg _) (le_of_lt (P.hp_pos c))))).mp hsum_sq_zero
  funext c t
  have hzero_inner :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun t' _ =>
      div_nonneg (sq_nonneg _) (le_of_lt (P.hp_pos c)))).mp (hzero_outer c (Finset.mem_univ c))
  have hcell : (W₂ c t - W₁ c t) ^ 2 / P.p c = 0 := hzero_inner t (Finset.mem_univ t)
  have hsq0 : (W₂ c t - W₁ c t) ^ 2 = 0 := by
    have hp : P.p c ≠ 0 := ne_of_gt (P.hp_pos c)
    exact (div_eq_zero_iff.mp hcell).resolve_right hp
  have hsub : W₂ c t - W₁ c t = 0 := sq_eq_zero_iff.mp hsq0
  linarith

/-! ### Second-Difference Operator `D₂` and Adjoint `D₂ᵀ` -/

/-- Second difference `(D₂ x)_k = x_{k+2} - 2 x_{k+1} + x_k` for `k < T - 2`. -/
def secondDiff (T : ℕ) (x : Fin T → ℝ) (k : Fin (T - 2)) : ℝ :=
  x ⟨k.val + 2, by omega⟩ - 2 * x ⟨k.val + 1, by omega⟩ + x ⟨k.val, by omega⟩

/-- Kernel entry `(D₂)_{k, t} ∈ {1, -2, 0}`. -/
def d2Coeff (k t : ℕ) : ℝ :=
  (if t = k + 2 then (1 : ℝ) else 0) +
  (if t = k + 1 then (-2 : ℝ) else 0) +
  (if t = k then (1 : ℝ) else 0)

/-- Adjoint second-difference operator `(D₂ᵀ q)_t = ∑_k q_k (D₂)_{k, t}`. -/
def d2Transpose (T : ℕ) (q : Fin (T - 2) → ℝ) (t : Fin T) : ℝ :=
  ∑ k : Fin (T - 2), q k * d2Coeff k.val t.val

lemma sum_d2Coeff_mul (T : ℕ) (x : Fin T → ℝ) (k : Fin (T - 2)) :
    ∑ t : Fin T, d2Coeff k.val t.val * x t = secondDiff T x k := by
  unfold d2Coeff secondDiff
  have hrew : ∀ t : Fin T,
      ((if t.val = k.val + 2 then (1 : ℝ) else 0) +
       (if t.val = k.val + 1 then (-2 : ℝ) else 0) +
       (if t.val = k.val then (1 : ℝ) else 0)) * x t =
      (if t = ⟨k.val + 2, by omega⟩ then x t else 0) +
      (if t = ⟨k.val + 1, by omega⟩ then (-2) * x t else 0) +
      (if t = ⟨k.val, by omega⟩ then x t else 0) := by
    intro t
    have h1 : (t.val = k.val + 2) ↔ (t = ⟨k.val + 2, by omega⟩) := by
      constructor <;> intro h <;> [exact Fin.ext h; exact congrArg Fin.val h]
    have h2 : (t.val = k.val + 1) ↔ (t = ⟨k.val + 1, by omega⟩) := by
      constructor <;> intro h <;> [exact Fin.ext h; exact congrArg Fin.val h]
    have h3 : (t.val = k.val) ↔ (t = ⟨k.val, by omega⟩) := by
      constructor <;> intro h <;> [exact Fin.ext h; exact congrArg Fin.val h]
    simp only [h1, h2, h3]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma sum_d2Coeff (T : ℕ) (k : Fin (T - 2)) :
    ∑ t : Fin T, d2Coeff k.val t.val = 0 := by
  have h := sum_d2Coeff_mul T (fun _ => 1) k
  simp only [mul_one, secondDiff] at h
  linarith

lemma sum_d2Transpose_mul (T : ℕ) (q : Fin (T - 2) → ℝ) (x : Fin T → ℝ) :
    ∑ t : Fin T, d2Transpose T q t * x t = ∑ k : Fin (T - 2), q k * secondDiff T x k := by
  unfold d2Transpose
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.mul_sum, sum_d2Coeff_mul]

lemma sum_d2Transpose (T : ℕ) (q : Fin (T - 2) → ℝ) :
    ∑ t : Fin T, d2Transpose T q t = 0 := by
  have h := sum_d2Transpose_mul T q (fun _ => 1)
  simp only [mul_one, secondDiff] at h
  rw [h]
  exact Finset.sum_eq_zero (fun k _ => by ring)

/-! ### Canonical Estimators (`CS-NT`, `CS-NYT`, `Minimax-Bias`) -/

/-- Callaway & Sant'Anna (2021) Never-Treated (`CS-NT`) weights on cohort `c ≥ 1`. -/
def csntTreated (P : Panel) (c : Fin P.C) (t : Fin P.T) : ℝ :=
  if P.g c ≤ t.val then P.targetWeight c.succ t
  else if t.val = P.g c - 1 then - P.cohortPostMass c
  else 0

/-- Callaway & Sant'Anna (2021) Never-Treated (`CS-NT`) full weight matrix. -/
def weightsCSNT (P : Panel) : Weights P :=
  Fin.cases (fun t => - ∑ c : Fin P.C, csntTreated P c t) (csntTreated P)

lemma sum_csntTreated (P : Panel) (c' : Fin P.C) :
    ∑ t : Fin P.T, csntTreated P c' t = 0 := by
  unfold csntTreated
  have hlt : P.g c' - 1 < P.T := by have := P.hg_lt c'; omega
  have hng : ¬ P.g c' ≤ P.g c' - 1 := by have := P.hg_ge c'; omega
  have hsplit :
      ∑ t : Fin P.T, (if P.g c' ≤ t.val then P.targetWeight c'.succ t
                      else if t.val = P.g c' - 1 then -P.cohortPostMass c' else 0) =
        (∑ t : Fin P.T, if P.g c' ≤ t.val then P.targetWeight c'.succ t else 0) +
        (∑ t : Fin P.T, if t = ⟨P.g c' - 1, hlt⟩ then -P.cohortPostMass c' else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have heq : (t.val = P.g c' - 1) ↔ (t = ⟨P.g c' - 1, hlt⟩) := by
      constructor <;> intro h <;> [exact Fin.ext h; exact congrArg Fin.val h]
    by_cases h1 : P.g c' ≤ t.val
    · have h2 : t ≠ ⟨P.g c' - 1, hlt⟩ := by
        intro ht
        have hval : t.val = P.g c' - 1 := congrArg Fin.val ht
        omega
      simp [h1, h2]
    · simp [h1, heq]
  rw [hsplit]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpost : (∑ t : Fin P.T, if P.g c' ≤ t.val then P.targetWeight c'.succ t else 0) =
      P.cohortPostMass c' := by
    unfold Panel.cohortPostMass
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : P.g c' ≤ t.val <;> simp [Panel.targetWeight_succ, h]
  linarith

lemma admissible_csnt (P : Panel) : Admissible P (weightsCSNT P) where
  att_unbiased := by
    intro c t hge
    simp [weightsCSNT, csntTreated, hge]
  cohort_fe := by
    intro c
    refine Fin.cases ?_ ?_ c
    · simp only [weightsCSNT, Fin.cases_zero, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      simp [sum_csntTreated]
    · intro c'
      simpa [weightsCSNT] using sum_csntTreated P c'
  time_fe := by
    intro t
    rw [Fin.sum_univ_succ]
    simp [weightsCSNT]

/-- Not-yet-treated pool share mass at period `t`: `P_{𝒩(t)} = p_0 + ∑_{g_c > t} p_c`. -/
def nytPoolMass (P : Panel) (t : Fin P.T) : ℝ :=
  ∑ c : Fin (P.C + 1), if ¬ P.isTreated c t then P.p c else 0

lemma nytPoolMass_pos (P : Panel) (t : Fin P.T) : 0 < nytPoolMass P t := by
  unfold nytPoolMass
  refine Finset.sum_pos' (fun c _ => ?_) ⟨0, Finset.mem_univ 0, ?_⟩
  · by_cases h : ¬ P.isTreated c t
    · simp [h, le_of_lt (P.hp_pos c)]
    · simp [h]
  · simp [Panel.isTreated, P.hp_pos 0]

/-- Callaway & Sant'Anna (2021) Not-Yet-Treated (`CS-NYT`) weights. -/
def weightsCSNYT (P : Panel) : Weights P :=
  fun c t =>
    Fin.cases 0 (fun c' => if P.g c' ≤ t.val then P.targetWeight c'.succ t
                           else if t.val = P.g c' - 1 then - P.cohortPostMass c' else 0) c
    - (if ¬ P.isTreated c t then
         (P.p c / nytPoolMass P t) * ∑ c₁ : Fin P.C, P.targetWeight c₁.succ t
       else 0)
    + ∑ c₁ : Fin P.C, if t.val = P.g c₁ - 1 then
        ∑ s : Fin P.T, if P.g c₁ ≤ s.val ∧ ¬ P.isTreated c s then
          P.targetWeight c₁.succ s * (P.p c / nytPoolMass P s)
        else 0
      else 0

/-- Post-treatment dual multiplier `q*_{c,k} = ∑_{t ≥ k+2} (t - k - 1) v_{c,t}` for `k ≥ g_c - 2`,
and `0` for `k < g_c - 2`. -/
def qStar (P : Panel) (c : Fin P.C) (k : Fin (P.T - 2)) : ℝ :=
  if P.g c ≤ k.val + 2 then
    ∑ t : Fin P.T, if k.val + 2 ≤ t.val then
      ((t.val - k.val - 1 : ℕ) : ℝ) * P.targetWeight c.succ t
    else 0
  else 0

lemma qStar_nonneg (P : Panel) (c : Fin P.C) (k : Fin (P.T - 2)) : 0 ≤ qStar P c k := by
  unfold qStar
  split_ifs
  · refine Finset.sum_nonneg (fun t _ => ?_)
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (P.targetWeight_nonneg c.succ t)
    · exact le_rfl
  · exact le_rfl

/-- Closed-form Minimax-Bias estimator `W^{MM-Bias}` (Proposition 1). -/
def weightsMinimaxBias (P : Panel) : Weights P :=
  Fin.cases
    (fun t => - ∑ c : Fin P.C, d2Transpose P.T (qStar P c) t)
    (fun c t => d2Transpose P.T (qStar P c) t)

/-! ### Pre-Trend-Bounded Smoothness Set `Δ(ε, M)` & Worst-Case Bias -/

/-- Per-cohort pre-trend-bounded smoothness set `Δ_c(ε, M)`. -/
structure InDeltaCohort (T g_c : ℕ) (eps M : ℝ) (δ : Fin T → ℝ) : Prop where
  pre_bound : ∀ t : Fin T, t.val < g_c → |δ t| ≤ eps
  d2_bound : ∀ k : Fin (T - 2), |secondDiff T δ k| ≤ M

/-- Full panel pre-trend-bounded smoothness set `Δ(ε, M)` (never-treated normalized to `0`). -/
structure InDelta (P : Panel) (eps M : ℝ) (δ : Path P) : Prop where
  zero_nt : ∀ t : Fin P.T, δ 0 t = 0
  cohort_in : ∀ c : Fin P.C, InDeltaCohort P.T (P.g c) eps M (δ c.succ)

lemma zero_inDeltaCohort (T g_c : ℕ) {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M) :
    InDeltaCohort T g_c eps M (fun _ => 0) where
  pre_bound := fun _ _ => by simpa using heps
  d2_bound := fun _ => by simp [secondDiff, hM]

lemma zero_inDelta (P : Panel) {eps M : ℝ} (heps : 0 ≤ eps) (hM : 0 ≤ M) :
    InDelta P eps M (fun _ _ => 0) where
  zero_nt := fun _ => rfl
  cohort_in := fun c => zero_inDeltaCohort P.T (P.g c) heps hM

lemma InDeltaCohort.neg {T g_c : ℕ} {eps M : ℝ} {δ : Fin T → ℝ}
    (h : InDeltaCohort T g_c eps M δ) :
    InDeltaCohort T g_c eps M (fun t => - δ t) where
  pre_bound := fun t ht => by simpa [abs_neg] using h.pre_bound t ht
  d2_bound := fun k => by
    have heq : secondDiff T (fun t => - δ t) k = - secondDiff T δ k := by
      unfold secondDiff; ring
    rw [heq, abs_neg]
    exact h.d2_bound k

lemma InDelta.neg {P : Panel} {eps M : ℝ} {δ : Path P} (h : InDelta P eps M δ) :
    InDelta P eps M (fun c t => - δ c t) where
  zero_nt := fun t => by simp [h.zero_nt t]
  cohort_in := fun c => (h.cohort_in c).neg

/-- Cohort bias `w_c · δ_c`. -/
def cohortBias (T : ℕ) (w δ : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, w t * δ t

/-- Overall estimator bias `⟨W, δ⟩ = ∑_{c,t} W_{c,t} δ_{c,t}`. -/
def bias (P : Panel) (W : Weights P) (δ : Path P) : ℝ :=
  ∑ c : Fin (P.C + 1), cohortBias P.T (W c) (δ c)

lemma bias_eq_sum_treated (P : Panel) (W : Weights P) {eps M : ℝ} {δ : Path P}
    (hδ : InDelta P eps M δ) :
    bias P W δ = ∑ c : Fin P.C, cohortBias P.T (W c.succ) (δ c.succ) := by
  unfold bias
  rw [Fin.sum_univ_succ]
  have h0 : cohortBias P.T (W 0) (δ 0) = 0 := by
    unfold cohortBias
    simp [hδ.zero_nt]
  rw [h0, zero_add]

lemma bias_neg (P : Panel) (W : Weights P) (δ : Path P) :
    bias P W (fun c t => - δ c t) = - bias P W δ := by
  unfold bias cohortBias
  simp_rw [mul_neg, Finset.sum_neg_distrib]

/-- Per-cohort worst-case bias `sup_{δ ∈ Δ_c(ε, M)} |w_c · δ|`. -/
noncomputable def cohortWorstCaseBias (T g_c : ℕ) (w : Fin T → ℝ) (eps M : ℝ) : ℝ :=
  sSup { b : ℝ | ∃ δ : Fin T → ℝ, InDeltaCohort T g_c eps M δ ∧ b = |cohortBias T w δ| }

/-- Overall worst-case bias `sup_{δ ∈ Δ(ε, M)} |⟨W, δ⟩|`. -/
noncomputable def worstCaseBias (P : Panel) (W : Weights P) (eps M : ℝ) : ℝ :=
  sSup { b : ℝ | ∃ δ : Path P, InDelta P eps M δ ∧ b = |bias P W δ| }

end

end EconConjectures.DiD
