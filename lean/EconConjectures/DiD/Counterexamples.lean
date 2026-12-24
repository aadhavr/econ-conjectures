import EconConjectures.DiD.Theorems

/-!
# Campaign ECON-004: Exact-Rational Counterexample Certificates (`Counterexamples.lean`)

Kernel-verified (zero `sorry`, zero `native_decide`, standard Lean axioms only)
exact-rational disproofs of universal `WorstCaseBias(CS-NT) ≤ WorstCaseBias(W)`:

1. **Witness 3 (`C = 2, T = 4, M = 10`):**
   `WorstCaseBias(CS-NYT) = 620 / 33 < 58 / 3 = WorstCaseBias(CS-NT)`.
2. **Witness 1A (`C = 3, T = 80, M = 0`):**
   `WorstCaseBias(BJS) = 1385275460 / 22220757 < 51312319 / 822991 = WorstCaseBias(CS-NT)`.
3. **Witness 1B (`C = 3, T = 80, M = 1 / 2000`):**
   `WorstCaseBias(BJS) = 209535882691 / 3333113550 < 310440744721 / 4937946000 = WorstCaseBias(CS-NT)`.

All `T = 80` sums are evaluated symbolically via 4-block closed-form arithmetic-progression
identities (no matrix inversion in Lean, no 80-term unrolling, no `native_decide`).
-/

open scoped BigOperators

namespace EconConjectures.DiD

noncomputable section

/-! ### Part 1: Witness 3 (`C = 2, T = 4`, `CS-NYT < CS-NT`) -/

/-- Witness 3 panel: `T = 4, C = 2, g = (2, 3), p = (1/10, 9/20, 9/20)`. -/
abbrev witness3Panel : Panel where
  T := 4
  C := 2
  hT := by omega
  hC := by omega
  g := ![2, 3]
  hg_ge := by intro c; fin_cases c <;> simp
  hg_lt := by intro c; fin_cases c <;> simp
  hg_strict := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  p := ![1 / 10, 9 / 20, 9 / 20]
  hp_pos := by intro c; fin_cases c <;> norm_num
  hp_sum := by rw [Fin.sum_univ_three]; norm_num

lemma witness3_S1 : witness3Panel.S1 = 27 / 20 := by
  unfold Panel.S1 witness3Panel
  rw [Fin.sum_univ_two]
  norm_num

lemma witness3_targetWeight_1 (t : Fin 4) :
    witness3Panel.targetWeight 1 t = if 2 ≤ t.val then (1 / 3 : ℝ) else 0 := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [h1, Panel.targetWeight_succ, witness3_S1]
  change (if (2 : ℕ) ≤ t.val then (9 / 20 : ℝ) / (27 / 20) else 0) = _
  split_ifs <;> norm_num

lemma witness3_targetWeight_2 (t : Fin 4) :
    witness3Panel.targetWeight 2 t = if 3 ≤ t.val then (1 / 3 : ℝ) else 0 := by
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  rw [h2, Panel.targetWeight_succ, witness3_S1]
  change (if (3 : ℕ) ≤ t.val then (9 / 20 : ℝ) / (27 / 20) else 0) = _
  split_ifs <;> norm_num

lemma witness3_postMass_0 : witness3Panel.cohortPostMass 0 = 2 / 3 := by
  unfold Panel.cohortPostMass
  rw [Fin.sum_univ_four]
  have h1 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  rw [h1]
  simp only [witness3_targetWeight_1]
  norm_num

lemma witness3_postMass_1 : witness3Panel.cohortPostMass 1 = 1 / 3 := by
  unfold Panel.cohortPostMass
  rw [Fin.sum_univ_four]
  have h2 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  rw [h2]
  simp only [witness3_targetWeight_2]
  norm_num

lemma witness3_csnt_1 : weightsCSNT witness3Panel 1 = ![0, -2 / 3, 1 / 3, 1 / 3] := by
  funext t
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [h1]
  simp only [weightsCSNT, Fin.cases_succ, csntTreated]
  rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl, witness3_postMass_0]
  fin_cases t <;> simp [witness3Panel, witness3_targetWeight_1] <;> norm_num

lemma witness3_csnt_2 : weightsCSNT witness3Panel 2 = ![0, 0, -1 / 3, 1 / 3] := by
  funext t
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  rw [h2]
  simp only [weightsCSNT, Fin.cases_succ, csntTreated]
  rw [show (1 : Fin 2).succ = (2 : Fin 3) from rfl, witness3_postMass_1]
  fin_cases t <;> simp [witness3Panel, witness3_targetWeight_2] <;> norm_num

lemma witness3_isTreated_0 (t : Fin 4) : ¬ witness3Panel.isTreated 0 t := by
  simp [Panel.isTreated]

lemma witness3_isTreated_1 (t : Fin 4) : witness3Panel.isTreated 1 t ↔ 2 ≤ t.val := by
  unfold Panel.isTreated
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, Fin.cases_succ]
  rfl

lemma witness3_isTreated_2 (t : Fin 4) : witness3Panel.isTreated 2 t ↔ 3 ≤ t.val := by
  unfold Panel.isTreated
  rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, Fin.cases_succ]
  rfl

lemma witness3_nytPoolMass (t : Fin 4) :
    nytPoolMass witness3Panel t = ![1, 1, 11 / 20, 1 / 10] t := by
  unfold nytPoolMass
  rw [Fin.sum_univ_three]
  simp only [witness3_isTreated_0, witness3_isTreated_1, witness3_isTreated_2]
  fin_cases t <;> simp [witness3Panel] <;> norm_num

lemma witness3_csnyt_1 : weightsCSNYT witness3Panel 1 = ![0, -2 / 3, 1 / 3, 1 / 3] := by
  funext t
  unfold weightsCSNYT
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [h1]
  simp only [Fin.cases_succ, witness3_postMass_0]
  rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl, show (1 : Fin 2).succ = (2 : Fin 3) from rfl]
  simp only [witness3_targetWeight_1, witness3_targetWeight_2, witness3_nytPoolMass,
    witness3_isTreated_1]
  fin_cases t <;> simp [Fin.sum_univ_four, witness3Panel] <;> norm_num

lemma witness3_csnyt_2 : weightsCSNYT witness3Panel 2 = ![0, 3 / 11, -20 / 33, 1 / 3] := by
  funext t
  unfold weightsCSNYT
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  rw [h2]
  simp only [Fin.cases_succ, witness3_postMass_1]
  rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl, show (1 : Fin 2).succ = (2 : Fin 3) from rfl]
  simp only [witness3_targetWeight_1, witness3_targetWeight_2, witness3_nytPoolMass,
    witness3_isTreated_2]
  fin_cases t <;> simp [Fin.sum_univ_four, witness3Panel] <;> norm_num

/-- Exact primal witness `δ*` for Witness 3 (simultaneously optimal for both `CS-NT` and `CS-NYT`). -/
def witness3Delta : Path witness3Panel :=
  ![![0, 0, 0, 0], ![-1, 1, 13, 35], ![-1, -1, 1, 13]]

lemma witness3Delta_inDelta : InDelta witness3Panel 1 10 witness3Delta where
  zero_nt := fun t => by fin_cases t <;> simp [witness3Delta]
  cohort_in := by
    intro c
    constructor
    · intro t ht
      fin_cases c <;> fin_cases t <;> simp [witness3Panel, witness3Delta] at ht ⊢ <;> norm_num
    · intro k
      fin_cases c <;> fin_cases k <;> simp [secondDiff, witness3Delta] <;> norm_num

/-- Exact worst-case bias of `CS-NT` on Witness 3 is `58 / 3`. -/
theorem witness3_csnt_bias :
    worstCaseBias witness3Panel (weightsCSNT witness3Panel) 1 10 = 58 / 3 := by
  let u : Fin 2 → Fin 4 → ℝ := ![ ![-1, 1, 0, 0], ![0, -1 / 3, 1 / 3, 0] ]
  let q : Fin 2 → Fin 2 → ℝ := ![ ![1, 1 / 3], ![0, 1 / 3] ]
  refine worstCaseBias_eq_of_primal_dual (by norm_num) (by norm_num) u q ?_ ?_ ?_
    witness3Delta witness3Delta_inDelta ?_
  · intro c t ht
    fin_cases c <;> fin_cases t <;> simp [witness3Panel, u] at ht ⊢
  · intro c t
    fin_cases c
    · change weightsCSNT witness3Panel 1 t = u 0 t + d2Transpose 4 (q 0) t
      rw [witness3_csnt_1]
      unfold d2Transpose
      rw [Fin.sum_univ_two]
      fin_cases t <;> simp [u, q, d2Coeff] <;> norm_num
    · change weightsCSNT witness3Panel 2 t = u 1 t + d2Transpose 4 (q 1) t
      rw [witness3_csnt_2]
      unfold d2Transpose
      rw [Fin.sum_univ_two]
      fin_cases t <;> simp [u, q, d2Coeff] <;> norm_num
  · rw [Fin.sum_univ_two]
    simp only [Nat.reduceSub, Fin.sum_univ_four, Fin.sum_univ_two, u, q]
    norm_num
  · rw [bias_eq_sum_treated witness3Panel (weightsCSNT witness3Panel) witness3Delta_inDelta]
    rw [Fin.sum_univ_two]
    change |cohortBias 4 (weightsCSNT witness3Panel 1) (witness3Delta 1) +
            cohortBias 4 (weightsCSNT witness3Panel 2) (witness3Delta 2)| = 58 / 3
    rw [witness3_csnt_1, witness3_csnt_2]
    unfold cohortBias
    simp only [Fin.sum_univ_four, witness3Delta]
    norm_num

/-- Exact worst-case bias of `CS-NYT` on Witness 3 is `620 / 33`. -/
theorem witness3_csnyt_bias :
    worstCaseBias witness3Panel (weightsCSNYT witness3Panel) 1 10 = 620 / 33 := by
  let u : Fin 2 → Fin 4 → ℝ := ![ ![-1, 1, 0, 0], ![0, -2 / 33, 2 / 33, 0] ]
  let q : Fin 2 → Fin 2 → ℝ := ![ ![1, 1 / 3], ![0, 1 / 3] ]
  refine worstCaseBias_eq_of_primal_dual (by norm_num) (by norm_num) u q ?_ ?_ ?_
    witness3Delta witness3Delta_inDelta ?_
  · intro c t ht
    fin_cases c <;> fin_cases t <;> simp [witness3Panel, u] at ht ⊢
  · intro c t
    fin_cases c
    · change weightsCSNYT witness3Panel 1 t = u 0 t + d2Transpose 4 (q 0) t
      rw [witness3_csnyt_1]
      unfold d2Transpose
      rw [Fin.sum_univ_two]
      fin_cases t <;> simp [u, q, d2Coeff] <;> norm_num
    · change weightsCSNYT witness3Panel 2 t = u 1 t + d2Transpose 4 (q 1) t
      rw [witness3_csnyt_2]
      unfold d2Transpose
      rw [Fin.sum_univ_two]
      fin_cases t <;> simp [u, q, d2Coeff] <;> norm_num
  · rw [Fin.sum_univ_two]
    simp only [Nat.reduceSub, Fin.sum_univ_four, Fin.sum_univ_two, u, q]
    norm_num
  · rw [bias_eq_sum_treated witness3Panel (weightsCSNYT witness3Panel) witness3Delta_inDelta]
    rw [Fin.sum_univ_two]
    change |cohortBias 4 (weightsCSNYT witness3Panel 1) (witness3Delta 1) +
            cohortBias 4 (weightsCSNYT witness3Panel 2) (witness3Delta 2)| = 620 / 33
    rw [witness3_csnyt_1, witness3_csnyt_2]
    unfold cohortBias
    simp only [Fin.sum_univ_four, witness3Delta]
    norm_num

/-- **Witness 3 Theorem:** On `C = 2, T = 4`, `CS-NYT` strictly beats `CS-NT` in worst-case bias. -/
theorem witness3_csnyt_lt_csnt :
    worstCaseBias witness3Panel (weightsCSNYT witness3Panel) 1 10 <
    worstCaseBias witness3Panel (weightsCSNT witness3Panel) 1 10 := by
  rw [witness3_csnyt_bias, witness3_csnt_bias]
  norm_num

/-! ### Part 2: 4-Block Symbolic Summation Helpers for `T = 80` -/

lemma sum_range_nat_cast (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

lemma sum_range_nat_mul_pred (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) * ((i : ℝ) - 1) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

lemma sum_Ico_const {a b : ℕ} (hab : a ≤ b) (c : ℝ) :
    ∑ _ ∈ Finset.Ico a b, c = ((b : ℝ) - (a : ℝ)) * c := by
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  rw [hcast]

lemma sum_Ico_nat_cast {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (i : ℝ) =
      ((b : ℝ) * ((b : ℝ) - 1) - (a : ℝ) * ((a : ℝ) - 1)) / 2 := by
  have h := Finset.sum_range_add_sum_Ico (fun i => (i : ℝ)) hab
  rw [sum_range_nat_cast, sum_range_nat_cast] at h
  linarith

lemma sum_Ico_nat_mul_pred {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (i : ℝ) * ((i : ℝ) - 1) =
      ((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) - (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2)) / 3 := by
  have h := Finset.sum_range_add_sum_Ico (fun i => (i : ℝ) * ((i : ℝ) - 1)) hab
  rw [sum_range_nat_mul_pred, sum_range_nat_mul_pred] at h
  linarith

/-- Split any `Fin 80` sum into the four witness time blocks `[0,2), [2,5), [5,14), [14,80)`. -/
lemma sum_fin80_split4 (f : ℕ → ℝ) :
    ∑ t : Fin 80, f t.val =
      (∑ i ∈ Finset.Ico 0 2, f i) +
      (∑ i ∈ Finset.Ico 2 5, f i) +
      (∑ i ∈ Finset.Ico 5 14, f i) +
      (∑ i ∈ Finset.Ico 14 80, f i) := by
  rw [Fin.sum_univ_eq_sum_range]
  have h1 : ∑ i ∈ Finset.range 80, f i =
      (∑ i ∈ Finset.range 14, f i) + ∑ i ∈ Finset.Ico 14 80, f i :=
    (Finset.sum_range_add_sum_Ico f (by omega)).symm
  have h2 : ∑ i ∈ Finset.range 14, f i =
      (∑ i ∈ Finset.range 5, f i) + ∑ i ∈ Finset.Ico 5 14, f i :=
    (Finset.sum_range_add_sum_Ico f (by omega)).symm
  have h3 : ∑ i ∈ Finset.range 5, f i =
      (∑ i ∈ Finset.range 2, f i) + ∑ i ∈ Finset.Ico 2 5, f i :=
    (Finset.sum_range_add_sum_Ico f (by omega)).symm
  have h4 : Finset.range 2 = Finset.Ico 0 2 := by ext i; simp
  rw [h1, h2, h3, h4]

/-- 4-block piecewise constant function on `Fin 80` with breakpoints `2, 5, 14`. -/
def block4 (a₀ a₁ a₂ a₃ : ℝ) (t : ℕ) : ℝ :=
  if t < 2 then a₀ else if t < 5 then a₁ else if t < 14 then a₂ else a₃

lemma sum_fin80_block4 (a₀ a₁ a₂ a₃ : ℝ) :
    ∑ t : Fin 80, block4 a₀ a₁ a₂ a₃ t.val =
      2 * a₀ + 3 * a₁ + 9 * a₂ + 66 * a₃ := by
  rw [sum_fin80_split4]
  have h0 : ∑ i ∈ Finset.Ico 0 2, block4 a₀ a₁ a₂ a₃ i = 2 * a₀ := by
    have hc : ∀ i ∈ Finset.Ico 0 2, block4 a₀ a₁ a₂ a₃ i = a₀ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨_, hlt⟩; simp [block4, hlt]
    rw [Finset.sum_congr rfl hc, sum_Ico_const (by omega)]; norm_num
  have h1 : ∑ i ∈ Finset.Ico 2 5, block4 a₀ a₁ a₂ a₃ i = 3 * a₁ := by
    have hc : ∀ i ∈ Finset.Ico 2 5, block4 a₀ a₁ a₂ a₃ i = a₁ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hge, hlt⟩
      have hnt : ¬ i < 2 := by omega
      simp [block4, hnt, hlt]
    rw [Finset.sum_congr rfl hc, sum_Ico_const (by omega)]; norm_num
  have h2 : ∑ i ∈ Finset.Ico 5 14, block4 a₀ a₁ a₂ a₃ i = 9 * a₂ := by
    have hc : ∀ i ∈ Finset.Ico 5 14, block4 a₀ a₁ a₂ a₃ i = a₂ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hge, hlt⟩
      have hn1 : ¬ i < 2 := by omega
      have hn2 : ¬ i < 5 := by omega
      simp [block4, hn1, hn2, hlt]
    rw [Finset.sum_congr rfl hc, sum_Ico_const (by omega)]; norm_num
  have h3 : ∑ i ∈ Finset.Ico 14 80, block4 a₀ a₁ a₂ a₃ i = 66 * a₃ := by
    have hc : ∀ i ∈ Finset.Ico 14 80, block4 a₀ a₁ a₂ a₃ i = a₃ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hge, _⟩
      have hn1 : ¬ i < 2 := by omega
      have hn2 : ¬ i < 5 := by omega
      have hn3 : ¬ i < 14 := by omega
      simp [block4, hn1, hn2, hn3]
    rw [Finset.sum_congr rfl hc, sum_Ico_const (by omega)]; norm_num
  rw [h0, h1, h2, h3]

lemma sum_fin80_t_block4 (a₀ a₁ a₂ a₃ : ℝ) :
    ∑ t : Fin 80, (t.val : ℝ) * block4 a₀ a₁ a₂ a₃ t.val =
      1 * a₀ + 9 * a₁ + 81 * a₂ + 3069 * a₃ := by
  rw [sum_fin80_split4 (fun i => (i : ℝ) * block4 a₀ a₁ a₂ a₃ i)]
  have h0 : ∑ i ∈ Finset.Ico (0 : ℕ) 2, (i : ℝ) * block4 a₀ a₁ a₂ a₃ i = 1 * a₀ := by
    have hc : ∀ i ∈ Finset.Ico (0 : ℕ) 2, (i : ℝ) * block4 a₀ a₁ a₂ a₃ i = (i : ℝ) * a₀ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨_, hlt⟩; simp [block4, hlt]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, sum_Ico_nat_cast (by omega)]; norm_num
  have h1 : ∑ i ∈ Finset.Ico (2 : ℕ) 5, (i : ℝ) * block4 a₀ a₁ a₂ a₃ i = 9 * a₁ := by
    have hc : ∀ i ∈ Finset.Ico (2 : ℕ) 5, (i : ℝ) * block4 a₀ a₁ a₂ a₃ i = (i : ℝ) * a₁ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hge, hlt⟩
      have hnt : ¬ i < 2 := by omega
      simp [block4, hnt, hlt]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, sum_Ico_nat_cast (by omega)]; norm_num
  have h2 : ∑ i ∈ Finset.Ico (5 : ℕ) 14, (i : ℝ) * block4 a₀ a₁ a₂ a₃ i = 81 * a₂ := by
    have hc : ∀ i ∈ Finset.Ico (5 : ℕ) 14, (i : ℝ) * block4 a₀ a₁ a₂ a₃ i = (i : ℝ) * a₂ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hge, hlt⟩
      have hn1 : ¬ i < 2 := by omega
      have hn2 : ¬ i < 5 := by omega
      simp [block4, hn1, hn2, hlt]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, sum_Ico_nat_cast (by omega)]; norm_num
  have h3 : ∑ i ∈ Finset.Ico (14 : ℕ) 80, (i : ℝ) * block4 a₀ a₁ a₂ a₃ i = 3069 * a₃ := by
    have hc : ∀ i ∈ Finset.Ico (14 : ℕ) 80, (i : ℝ) * block4 a₀ a₁ a₂ a₃ i = (i : ℝ) * a₃ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hge, _⟩
      have hn1 : ¬ i < 2 := by omega
      have hn2 : ¬ i < 5 := by omega
      have hn3 : ¬ i < 14 := by omega
      simp [block4, hn1, hn2, hn3]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, sum_Ico_nat_cast (by omega)]; norm_num
  rw [h0, h1, h2, h3]

lemma sum_fin80_t_pred_block4 (a₀ a₁ a₂ a₃ : ℝ) :
    ∑ t : Fin 80, (t.val : ℝ) * ((t.val : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ t.val =
      0 * a₀ + 20 * a₁ + 708 * a₂ + 163592 * a₃ := by
  rw [sum_fin80_split4 (fun i => (i : ℝ) * ((i : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ i)]
  have h0 : ∑ i ∈ Finset.Ico (0 : ℕ) 2, (i : ℝ) * ((i : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ i = 0 * a₀ := by
    have hc : ∀ i ∈ Finset.Ico (0 : ℕ) 2, (i : ℝ) * ((i : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ i =
        (i : ℝ) * ((i : ℝ) - 1) * a₀ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨_, hlt⟩; simp [block4, hlt]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, sum_Ico_nat_mul_pred (by omega)]; norm_num
  have h1 : ∑ i ∈ Finset.Ico (2 : ℕ) 5, (i : ℝ) * ((i : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ i = 20 * a₁ := by
    have hc : ∀ i ∈ Finset.Ico (2 : ℕ) 5, (i : ℝ) * ((i : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ i =
        (i : ℝ) * ((i : ℝ) - 1) * a₁ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hge, hlt⟩
      have hnt : ¬ i < 2 := by omega
      simp [block4, hnt, hlt]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, sum_Ico_nat_mul_pred (by omega)]; norm_num
  have h2 : ∑ i ∈ Finset.Ico (5 : ℕ) 14, (i : ℝ) * ((i : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ i = 708 * a₂ := by
    have hc : ∀ i ∈ Finset.Ico (5 : ℕ) 14, (i : ℝ) * ((i : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ i =
        (i : ℝ) * ((i : ℝ) - 1) * a₂ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hge, hlt⟩
      have hn1 : ¬ i < 2 := by omega
      have hn2 : ¬ i < 5 := by omega
      simp [block4, hn1, hn2, hlt]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, sum_Ico_nat_mul_pred (by omega)]; norm_num
  have h3 : ∑ i ∈ Finset.Ico (14 : ℕ) 80, (i : ℝ) * ((i : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ i = 163592 * a₃ := by
    have hc : ∀ i ∈ Finset.Ico (14 : ℕ) 80, (i : ℝ) * ((i : ℝ) - 1) * block4 a₀ a₁ a₂ a₃ i =
        (i : ℝ) * ((i : ℝ) - 1) * a₃ := by
      intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hge, _⟩
      have hn1 : ¬ i < 2 := by omega
      have hn2 : ¬ i < 5 := by omega
      have hn3 : ¬ i < 14 := by omega
      simp [block4, hn1, hn2, hn3]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, sum_Ico_nat_mul_pred (by omega)]; norm_num
  rw [h0, h1, h2, h3]

/-- Closed-form sum of `(t - k - 1) * c` over `t ∈ [a, b)` when `k + 2 ≤ a ≤ b`. -/
lemma sum_Ico_bds_const {a b k : ℕ} (hka : k + 2 ≤ a) (hab : a ≤ b) (c : ℝ) :
    ∑ i ∈ Finset.Ico a b, (if k + 2 ≤ i then ((i - k - 1 : ℕ) : ℝ) * c else 0) =
      (((b : ℝ) * ((b : ℝ) - 1) - (a : ℝ) * ((a : ℝ) - 1)) / 2 -
        ((k : ℝ) + 1) * ((b : ℝ) - (a : ℝ))) * c := by
  have hrew : ∀ i ∈ Finset.Ico a b,
      (if k + 2 ≤ i then ((i - k - 1 : ℕ) : ℝ) * c else 0) =
      ((i : ℝ) - ((k : ℝ) + 1)) * c := by
    intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨hai, _⟩
    have hki : k + 2 ≤ i := le_trans hka hai
    have hcast : ((i - k - 1 : ℕ) : ℝ) = (i : ℝ) - ((k : ℝ) + 1) := by
      have : i - k - 1 + (k + 1) = i := by omega
      have hc : ((i - k - 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast this
      push_cast at hc; linarith
    simp [hki, hcast]
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, Finset.sum_sub_distrib,
      sum_Ico_nat_cast hab, sum_Ico_const hab]
  ring

/-- For any `k ≥ g_c - 2`, if `w t ≥ 0` on `t ≥ g_c`, then `canonicalDualQ T g_c w α k ≥ 0`
automatically (since `canonicalDualU` vanishes for `t ≥ g_c`). -/
lemma canonicalDualQ_nonneg_of_ge {T g_c : ℕ} (w : Fin T → ℝ) (α : ℝ)
    (hw_post : ∀ t : Fin T, g_c ≤ t.val → 0 ≤ w t)
    (k : Fin (T - 2)) (hk : g_c ≤ k.val + 2) :
    0 ≤ canonicalDualQ T g_c w α k := by
  unfold canonicalDualQ backwardDoubleSum
  refine Finset.sum_nonneg (fun t _ => ?_)
  by_cases hkt : k.val + 2 ≤ t.val
  · have hgt : g_c ≤ t.val := le_trans hk hkt
    have hu0 : canonicalDualU T g_c α t = 0 := by
      unfold canonicalDualU
      have h0 : t.val ≠ 0 := by omega
      have h1 : t.val ≠ g_c - 1 := by omega
      simp [h0, h1]
    simp only [hkt, ↓reduceIte, hu0, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hw_post t hgt)
  · simp [hkt]

/-- Closed-form split for `canonicalDualQ 80 g_c w α k` on `k < g_c - 2` when `w` is a `block4`
function (with `g_c ≤ 14`), avoiding any 80-term kernel expansion. -/
lemma canonicalDualQ_fin80_block4_eq {g_c : ℕ} (hg : 2 ≤ g_c) (hg14 : g_c ≤ 14)
    (a₀ a₁ a₂ a₃ α : ℝ) (k : Fin 78) (hk : k.val + 2 < g_c) :
    canonicalDualQ 80 g_c (fun t => block4 a₀ a₁ a₂ a₃ t.val) α k =
      (∑ i ∈ Finset.Ico 0 14,
        if k.val + 2 ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * block4 a₀ a₁ a₂ a₃ i else 0) +
      (3069 - 66 * ((k.val : ℝ) + 1)) * a₃ -
      ((g_c - 1 - k.val - 1 : ℕ) : ℝ) * α := by
  unfold canonicalDualQ backwardDoubleSum
  have hrew_sub :
      ∑ t : Fin 80, (if k.val + 2 ≤ t.val then
          ((t.val - k.val - 1 : ℕ) : ℝ) * (block4 a₀ a₁ a₂ a₃ t.val - canonicalDualU 80 g_c α t) else 0) =
      (∑ t : Fin 80, if k.val + 2 ≤ t.val then ((t.val - k.val - 1 : ℕ) : ℝ) * block4 a₀ a₁ a₂ a₃ t.val else 0) -
      (∑ t : Fin 80, if k.val + 2 ≤ t.val then ((t.val - k.val - 1 : ℕ) : ℝ) * canonicalDualU 80 g_c α t else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs <;> ring
  rw [hrew_sub]
  -- Evaluate the u_α sum: only t = g_c - 1 satisfies k + 2 ≤ t and u ≠ 0!
  have hu_sum :
      ∑ t : Fin 80, (if k.val + 2 ≤ t.val then ((t.val - k.val - 1 : ℕ) : ℝ) * canonicalDualU 80 g_c α t else 0) =
      ((g_c - 1 - k.val - 1 : ℕ) : ℝ) * α := by
    have hlt : g_c - 1 < 80 := by omega
    have hrew : ∀ t : Fin 80,
        (if k.val + 2 ≤ t.val then ((t.val - k.val - 1 : ℕ) : ℝ) * canonicalDualU 80 g_c α t else 0) =
        if t = ⟨g_c - 1, hlt⟩ then ((g_c - 1 - k.val - 1 : ℕ) : ℝ) * α else 0 := by
      intro t
      by_cases ht : t = ⟨g_c - 1, hlt⟩
      · subst ht
        have hle : k.val + 2 ≤ g_c - 1 := by omega
        have hne0 : g_c - 1 ≠ 0 := by omega
        simp [canonicalDualU, hle, hne0]
      · have hne1 : t.val ≠ g_c - 1 := fun h => ht (Fin.ext h)
        by_cases hle : k.val + 2 ≤ t.val
        · have hne0 : t.val ≠ 0 := by omega
          simp [ht, hle, canonicalDualU, hne0, hne1]
        · simp [ht, hle]
    rw [Finset.sum_congr rfl (fun t _ => hrew t)]
    simp [Finset.sum_ite_eq']
  -- Split the w sum at t = 14
  have hw_sum :
      ∑ t : Fin 80, (if k.val + 2 ≤ t.val then ((t.val - k.val - 1 : ℕ) : ℝ) * block4 a₀ a₁ a₂ a₃ t.val else 0) =
      (∑ i ∈ Finset.Ico 0 14,
        if k.val + 2 ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * block4 a₀ a₁ a₂ a₃ i else 0) +
      (3069 - 66 * ((k.val : ℝ) + 1)) * a₃ := by
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      if k.val + 2 ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * block4 a₀ a₁ a₂ a₃ i else 0)]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 14 ≤ 80)]
    have h0 : Finset.range 14 = Finset.Ico 0 14 := by ext i; simp
    rw [h0]
    have htail :
        (∑ i ∈ Finset.Ico 14 80,
          if k.val + 2 ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * block4 a₀ a₁ a₂ a₃ i else 0) =
        (3069 - 66 * ((k.val : ℝ) + 1)) * a₃ := by
      have hc : ∀ i ∈ Finset.Ico 14 80,
          (if k.val + 2 ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * block4 a₀ a₁ a₂ a₃ i else 0) =
          (if k.val + 2 ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * a₃ else 0) := by
        intro i hi
        rcases Finset.mem_Ico.mp hi with ⟨hge, _⟩
        have hn1 : ¬ i < 2 := by omega
        have hn2 : ¬ i < 5 := by omega
        have hn3 : ¬ i < 14 := by omega
        simp [block4, hn1, hn2, hn3]
      rw [Finset.sum_congr rfl hc, sum_Ico_bds_const (by omega) (by omega)]
      ring
    rw [htail]
  rw [hu_sum, hw_sum]

/-! ### Part 3: Witness 1A (`M = 0`) & Witness 1B (`M = 1/2000`) (`C = 3, T = 80`) -/

/-- Witness 1 panel (`C = 3, T = 80, g = (2, 5, 14), p = (1/10000, 73/100, 27/200, 1349/10000)`). -/
abbrev witness1Panel : Panel where
  T := 80
  C := 3
  hT := by omega
  hC := by omega
  g := ![2, 5, 14]
  hg_ge := by intro c; fin_cases c <;> simp
  hg_lt := by intro c; fin_cases c <;> simp
  hg_strict := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  p := ![1 / 10000, 73 / 100, 27 / 200, 1349 / 10000]
  hp_pos := by intro c; fin_cases c <;> norm_num
  hp_sum := by rw [Fin.sum_univ_four]; norm_num

lemma witness1_S1 : witness1Panel.S1 = 189921 / 2500 := by
  unfold Panel.S1 witness1Panel
  rw [Fin.sum_univ_three]
  norm_num

lemma witness1_targetWeight_1 (t : Fin 80) :
    witness1Panel.targetWeight 1 t = if 2 ≤ t.val then (1825 / 189921 : ℝ) else 0 := by
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  rw [h1, Panel.targetWeight_succ, witness1_S1]
  change (if (2 : ℕ) ≤ t.val then (73 / 100 : ℝ) / (189921 / 2500) else 0) = _
  split_ifs <;> norm_num

lemma witness1_targetWeight_2 (t : Fin 80) :
    witness1Panel.targetWeight 2 t = if 5 ≤ t.val then (225 / 126614 : ℝ) else 0 := by
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  rw [h2, Panel.targetWeight_succ, witness1_S1]
  change (if (5 : ℕ) ≤ t.val then (27 / 200 : ℝ) / (189921 / 2500) else 0) = _
  split_ifs <;> norm_num

lemma witness1_targetWeight_3 (t : Fin 80) :
    witness1Panel.targetWeight 3 t = if 14 ≤ t.val then (1349 / 759684 : ℝ) else 0 := by
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [h3, Panel.targetWeight_succ, witness1_S1]
  change (if (14 : ℕ) ≤ t.val then (1349 / 10000 : ℝ) / (189921 / 2500) else 0) = _
  split_ifs <;> norm_num

lemma witness1_postMass_0 : witness1Panel.cohortPostMass 0 = 47450 / 63307 := by
  unfold Panel.cohortPostMass
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  rw [h1]
  have hrew : ∀ t : Fin 80, witness1Panel.targetWeight 1 t =
      block4 0 (1825 / 189921) (1825 / 189921) (1825 / 189921) t.val := by
    intro t; rw [witness1_targetWeight_1]; unfold block4
    by_cases h : t.val < 2
    · have h2 : ¬ 2 ≤ t.val := by omega
      simp [h, h2]
    · have h2 : 2 ≤ t.val := by omega
      simp [h, h2]
  simp_rw [hrew, sum_fin80_block4]; norm_num

lemma witness1_postMass_1 : witness1Panel.cohortPostMass 1 = 16875 / 126614 := by
  unfold Panel.cohortPostMass
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  rw [h2]
  have hrew : ∀ t : Fin 80, witness1Panel.targetWeight 2 t =
      block4 0 0 (225 / 126614) (225 / 126614) t.val := by
    intro t; rw [witness1_targetWeight_2]; unfold block4
    by_cases h1 : t.val < 2
    · have h5 : ¬ 5 ≤ t.val := by omega
      simp [h1, h5]
    · by_cases h2 : t.val < 5
      · have h5 : ¬ 5 ≤ t.val := by omega
        simp [h1, h2, h5]
      · have h5 : 5 ≤ t.val := by omega
        simp [h1, h2, h5]
  simp_rw [hrew, sum_fin80_block4]; norm_num

lemma witness1_postMass_2 : witness1Panel.cohortPostMass 2 = 14839 / 126614 := by
  unfold Panel.cohortPostMass
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [h3]
  have hrew : ∀ t : Fin 80, witness1Panel.targetWeight 3 t =
      block4 0 0 0 (1349 / 759684) t.val := by
    intro t; rw [witness1_targetWeight_3]; unfold block4
    by_cases h1 : t.val < 2
    · have h14 : ¬ 14 ≤ t.val := by omega
      simp [h1, h14]
    · by_cases h2 : t.val < 5
      · have h14 : ¬ 14 ≤ t.val := by omega
        simp [h1, h2, h14]
      · by_cases h3 : t.val < 14
        · have h14 : ¬ 14 ≤ t.val := by omega
          simp [h1, h2, h3, h14]
        · have h14 : 14 ≤ t.val := by omega
          simp [h1, h2, h3, h14]
  simp_rw [hrew, sum_fin80_block4]; norm_num

/-- Exact 4-block `BJS` weights for Witness 1A/1B (certified via `IsBJS`). -/
def witness1BJS : Weights witness1Panel :=
  ![fun t => block4 (2977943 / 47860092) (8913389 / 143580276) (8902189 / 143580276) (-3333 / 253228) t.val,
    fun t => block4 (-23725 / 63307) (1825 / 189921) (1825 / 189921) (1825 / 189921) t.val,
    fun t => block4 (11225 / 126614) (-39325 / 379842) (225 / 126614) (225 / 126614) t.val,
    fun t => block4 (10715107 / 47860092) (4571761 / 143580276) (-10537039 / 143580276) (1349 / 759684) t.val]

/-- Exact kernel proof that `witness1BJS` satisfies the BJS normal equations (`IsBJS`),
so by `IsBJS.unique` it is the UNIQUE BJS imputation estimator on `witness1Panel`. -/
theorem witness1_isBJS : IsBJS witness1Panel witness1BJS := by
  have hadm : Admissible witness1Panel witness1BJS := {
    att_unbiased := by
      intro c t hge
      fin_cases c
      · change witness1BJS 1 t = witness1Panel.targetWeight 1 t
        rw [witness1_targetWeight_1]
        have hge2 : 2 ≤ t.val := by simpa [witness1Panel] using hge
        unfold witness1BJS block4; dsimp
        split_ifs <;> first | omega | rfl
      · change witness1BJS 2 t = witness1Panel.targetWeight 2 t
        rw [witness1_targetWeight_2]
        have hge5 : 5 ≤ t.val := by simpa [witness1Panel] using hge
        unfold witness1BJS block4; dsimp
        split_ifs <;> first | omega | rfl
      · change witness1BJS 3 t = witness1Panel.targetWeight 3 t
        rw [witness1_targetWeight_3]
        have hge14 : 14 ≤ t.val := by simpa [witness1Panel] using hge
        unfold witness1BJS block4; dsimp
        split_ifs <;> first | omega | rfl
    cohort_fe := by
      intro c
      fin_cases c
      · change ∑ t : Fin 80, block4 (2977943 / 47860092) (8913389 / 143580276) (8902189 / 143580276) (-3333 / 253228) t.val = 0
        rw [sum_fin80_block4]; norm_num
      · change ∑ t : Fin 80, block4 (-23725 / 63307) (1825 / 189921) (1825 / 189921) (1825 / 189921) t.val = 0
        rw [sum_fin80_block4]; norm_num
      · change ∑ t : Fin 80, block4 (11225 / 126614) (-39325 / 379842) (225 / 126614) (225 / 126614) t.val = 0
        rw [sum_fin80_block4]; norm_num
      · change ∑ t : Fin 80, block4 (10715107 / 47860092) (4571761 / 143580276) (-10537039 / 143580276) (1349 / 759684) t.val = 0
        rw [sum_fin80_block4]; norm_num
    time_fe := by
      intro t
      rw [Fin.sum_univ_four]
      unfold witness1BJS block4; dsimp
      split_ifs <;> first | omega | norm_num
  }
  refine ⟨hadm, ?_⟩
  let μ : Fin 4 → ℝ :=
    ![-7444857500 / 11965023, 32500 / 63307, -1122500 / 1709289, -19857500 / 11965023]
  let γ : Fin 80 → ℝ :=
    fun t => block4 0 (7300000 / 5127867) (11300000 / 5127867) (9019700000 / 11965023) t.val
  refine ⟨μ, γ, ?_⟩
  intro c t hnt
  fin_cases c
  · change witness1BJS 0 t = -(1 / 10000 : ℝ) * (μ 0 + γ t)
    dsimp [witness1BJS, μ, γ, block4]
    split_ifs <;> first | omega | norm_num
  · have hlt : t.val < 2 := by
      unfold Panel.isTreated at hnt
      rw [show ((fun i => i) ⟨1, by decide⟩ : Fin 4) = (0 : Fin 3).succ from rfl] at hnt
      simp only [Fin.cases_succ, witness1Panel] at hnt
      have : ¬ 2 ≤ t.val := by simpa using hnt
      omega
    change witness1BJS 1 t = -(73 / 100 : ℝ) * (μ 1 + γ t)
    dsimp [witness1BJS, μ, γ, block4]
    split_ifs <;> first | omega | norm_num
  · have hlt : t.val < 5 := by
      unfold Panel.isTreated at hnt
      rw [show ((fun i => i) ⟨2, by decide⟩ : Fin 4) = (1 : Fin 3).succ from rfl] at hnt
      simp only [Fin.cases_succ, witness1Panel] at hnt
      have : ¬ 5 ≤ t.val := by simpa using hnt
      omega
    change witness1BJS 2 t = -(27 / 200 : ℝ) * (μ 2 + γ t)
    dsimp [witness1BJS, μ, γ, block4]
    split_ifs <;> first | omega | norm_num
  · have hlt : t.val < 14 := by
      unfold Panel.isTreated at hnt
      rw [show ((fun i => i) ⟨3, by decide⟩ : Fin 4) = (2 : Fin 3).succ from rfl] at hnt
      simp only [Fin.cases_succ, witness1Panel] at hnt
      have : ¬ 14 ≤ t.val := by simpa using hnt
      omega
    change witness1BJS 3 t = -(1349 / 10000 : ℝ) * (μ 3 + γ t)
    dsimp [witness1BJS, μ, γ, block4]
    split_ifs <;> first | omega | norm_num

/-- Exact moment sums for `witness1BJS` on all three treated cohorts. -/
lemma witness1BJS_moments :
    (∑ t : Fin 80, (t.val : ℝ) * witness1BJS 1 t = 1898000 / 63307) ∧
    (∑ t : Fin 80, (t.val : ℝ) * witness1BJS 2 t = 301000 / 63307) ∧
    (∑ t : Fin 80, (t.val : ℝ) * witness1BJS 3 t = 26980 / 1709289) ∧
    (∑ t : Fin 80, (t.val : ℝ) * ((t.val : ℝ) - 1) * witness1BJS 1 t = 299884000 / 189921) ∧
    (∑ t : Fin 80, (t.val : ℝ) * ((t.val : ℝ) - 1) * witness1BJS 2 t = 55058000 / 189921) ∧
    (∑ t : Fin 80, (t.val : ℝ) * ((t.val : ℝ) - 1) * witness1BJS 3 t = 1226456840 / 5127867) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [witness1BJS, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, sum_fin80_t_block4, sum_fin80_t_pred_block4] <;>
    norm_num

/-- Exact moment sums for `weightsCSNT witness1Panel` on all three treated cohorts. -/
lemma witness1CSNT_moments :
    (∑ t : Fin 80, (t.val : ℝ) * weightsCSNT witness1Panel 1 t = 1874275 / 63307) ∧
    (∑ t : Fin 80, (t.val : ℝ) * weightsCSNT witness1Panel 2 t = 320625 / 63307) ∧
    (∑ t : Fin 80, (t.val : ℝ) * weightsCSNT witness1Panel 3 t = 994213 / 253228) ∧
    (∑ t : Fin 80, (t.val : ℝ) * ((t.val : ℝ) - 1) * weightsCSNT witness1Panel 1 t = 299884000 / 189921) ∧
    (∑ t : Fin 80, (t.val : ℝ) * ((t.val : ℝ) - 1) * weightsCSNT witness1Panel 2 t = 18382500 / 63307) ∧
    (∑ t : Fin 80, (t.val : ℝ) * ((t.val : ℝ) - 1) * weightsCSNT witness1Panel 3 t = 51699076 / 189921) := by
  have h1 : ∀ t : Fin 80, weightsCSNT witness1Panel 1 t =
      block4 0 (1825 / 189921) (1825 / 189921) (1825 / 189921) t.val +
      if t = ⟨1, by decide⟩ then (-47450 / 63307 : ℝ) else 0 := by
    intro t
    have hs : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    rw [hs]; simp only [weightsCSNT, Fin.cases_succ, csntTreated]
    rw [show (0 : Fin 3).succ = (1 : Fin 4) from rfl, witness1_targetWeight_1, witness1_postMass_0]
    by_cases h : t.val = 1
    · have ht : t = ⟨1, by decide⟩ := Fin.ext h
      rw [ht]; unfold block4; dsimp [witness1Panel]; norm_num
    · have ht : t ≠ ⟨1, by decide⟩ := fun heq => h (congrArg Fin.val heq)
      dsimp [witness1Panel, block4]
      simp only [ht, h, ↓reduceIte, add_zero]
      split_ifs <;> first | omega | norm_num
  have h2 : ∀ t : Fin 80, weightsCSNT witness1Panel 2 t =
      block4 0 0 (225 / 126614) (225 / 126614) t.val +
      if t = ⟨4, by decide⟩ then (-16875 / 126614 : ℝ) else 0 := by
    intro t
    have hs : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    rw [hs]; simp only [weightsCSNT, Fin.cases_succ, csntTreated]
    rw [show (1 : Fin 3).succ = (2 : Fin 4) from rfl, witness1_targetWeight_2, witness1_postMass_1]
    by_cases h : t.val = 4
    · have ht : t = ⟨4, by decide⟩ := Fin.ext h
      rw [ht]; unfold block4; dsimp [witness1Panel]; norm_num
    · have ht : t ≠ ⟨4, by decide⟩ := fun heq => h (congrArg Fin.val heq)
      dsimp [witness1Panel, block4]
      simp only [ht, h, ↓reduceIte, add_zero]
      split_ifs <;> first | omega | norm_num
  have h3 : ∀ t : Fin 80, weightsCSNT witness1Panel 3 t =
      block4 0 0 0 (1349 / 759684) t.val +
      if t = ⟨13, by decide⟩ then (-14839 / 126614 : ℝ) else 0 := by
    intro t
    have hs : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    rw [hs]; simp only [weightsCSNT, Fin.cases_succ, csntTreated]
    rw [show (2 : Fin 3).succ = (3 : Fin 4) from rfl, witness1_targetWeight_3, witness1_postMass_2]
    by_cases h : t.val = 13
    · have ht : t = ⟨13, by decide⟩ := Fin.ext h
      rw [ht]; unfold block4; dsimp [witness1Panel]; norm_num
    · have ht : t ≠ ⟨13, by decide⟩ := fun heq => h (congrArg Fin.val heq)
      dsimp [witness1Panel, block4]
      simp only [ht, h, ↓reduceIte, add_zero]
      split_ifs <;> first | omega | norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [h1, mul_add, Finset.sum_add_distrib, sum_fin80_t_block4, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  · simp_rw [h2, mul_add, Finset.sum_add_distrib, sum_fin80_t_block4, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  · simp_rw [h3, mul_add, Finset.sum_add_distrib, sum_fin80_t_block4, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  · simp_rw [h1, mul_add, Finset.sum_add_distrib, sum_fin80_t_pred_block4, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  · simp_rw [h2, mul_add, Finset.sum_add_distrib, sum_fin80_t_pred_block4, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  · simp_rw [h3, mul_add, Finset.sum_add_distrib, sum_fin80_t_pred_block4, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num

lemma sum_Ico_0_14_eq (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico 0 14, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  have h0 : Finset.Ico 0 14 = Finset.range 14 := by ext i; simp
  rw [h0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-- Non-negativity of `canonicalDualQ` for `witness1BJS` on all three cohorts (`k < 78`). -/
lemma witness1BJS_canonicalDualQ_nonneg :
    let α : Fin 3 → ℝ := ![1898000 / 63307, 75250 / 63307, 26980 / 22220757]
    ∀ c : Fin 3, ∀ k : Fin 78,
      0 ≤ canonicalDualQ 80 (witness1Panel.g c) (witness1BJS c.succ) (α c) k := by
  intro α c k
  fin_cases c
  · -- Cohort 1 (g_1 = 2): every k satisfies 2 ≤ k + 2!
    exact canonicalDualQ_nonneg_of_ge (witness1BJS 1) (α 0)
      (fun t ht => by
        have hge : 2 ≤ t.val := by simpa [witness1Panel] using ht
        unfold witness1BJS block4; dsimp
        split_ifs <;> first | omega | norm_num) k (by simp [witness1Panel])
  · -- Cohort 2 (g_2 = 5): k ≥ 3 automatic; k ∈ {0, 1, 2} checked via closed-form block formula
    by_cases hk : 5 ≤ k.val + 2
    · exact canonicalDualQ_nonneg_of_ge (witness1BJS 2) (α 1)
        (fun t ht => by
          have hge : 5 ≤ t.val := by simpa [witness1Panel] using ht
          unfold witness1BJS block4; dsimp
          split_ifs <;> first | omega | norm_num) k hk
    · have hklt : k.val + 2 < 5 := by omega
      change 0 ≤ canonicalDualQ 80 5 (fun t => block4 (11225 / 126614) (-39325 / 379842) (225 / 126614) (225 / 126614) t.val) (75250 / 63307) k
      rw [canonicalDualQ_fin80_block4_eq (by omega) (by omega) _ _ _ _ _ k hklt, sum_Ico_0_14_eq]
      have hkv : k.val < 3 := by omega
      interval_cases h : k.val
      all_goals
        simp only [block4]
        norm_num
  · -- Cohort 3 (g_3 = 14): k ≥ 12 automatic; k ∈ {0..11} checked via closed-form block formula
    by_cases hk : 14 ≤ k.val + 2
    · exact canonicalDualQ_nonneg_of_ge (witness1BJS 3) (α 2)
        (fun t ht => by
          have hge : 14 ≤ t.val := by simpa [witness1Panel] using ht
          unfold witness1BJS block4; dsimp
          split_ifs <;> first | omega | norm_num) k hk
    · have hklt : k.val + 2 < 14 := by omega
      change 0 ≤ canonicalDualQ 80 14 (fun t => block4 (10715107 / 47860092) (4571761 / 143580276) (-10537039 / 143580276) (1349 / 759684) t.val) (26980 / 22220757) k
      rw [canonicalDualQ_fin80_block4_eq (by omega) (by omega) _ _ _ _ _ k hklt, sum_Ico_0_14_eq]
      have hkv : k.val < 12 := by omega
      interval_cases h : k.val
      all_goals
        simp only [block4]
        norm_num

/-- Non-negativity of `canonicalDualQ` for `weightsCSNT witness1Panel` on all three cohorts.
Notice for `CS-NT`, on `t ≥ k + 2` when `k + 2 < g_c`, `w_t = 0` except at `t = g_c - 1`
(where `w_{g_c-1} = -v_{c,•}`) and `t ≥ g_c` (where `w_t = v_c`)! -/
lemma witness1CSNT_canonicalDualQ_nonneg :
    let α : Fin 3 → ℝ := ![1874275 / 63307, 320625 / 253228, 994213 / 3291964]
    ∀ c : Fin 3, ∀ k : Fin 78,
      0 ≤ canonicalDualQ 80 (witness1Panel.g c) (weightsCSNT witness1Panel c.succ) (α c) k := by
  intro α c k
  have hcsnt_q_formula : ∀ (c' : Fin 3) (gc : ℕ) (hgc : witness1Panel.g c' = gc)
      (v_c v_sum a_c : ℝ)
      (hv_post : ∀ t : Fin 80, gc ≤ t.val → weightsCSNT witness1Panel c'.succ t = v_c)
      (hv_gm1 : weightsCSNT witness1Panel c'.succ ⟨gc - 1, by have := witness1Panel.hg_lt c'; omega⟩ = -v_sum)
      (hv_pre : ∀ t : Fin 80, t.val < gc - 1 → weightsCSNT witness1Panel c'.succ t = 0)
      (hk : k.val + 2 < gc),
      canonicalDualQ 80 gc (weightsCSNT witness1Panel c'.succ) a_c k =
        (((80 : ℝ) * 79 - (gc : ℝ) * ((gc : ℝ) - 1)) / 2 - ((k.val : ℝ) + 1) * (80 - (gc : ℝ))) * v_c -
        ((gc - 1 - k.val - 1 : ℕ) : ℝ) * (v_sum + a_c) := by
    intro c' gc hgc v_c v_sum a_c hv_post hv_gm1 hv_pre hk
    have hgc2 : 2 ≤ gc := hgc ▸ witness1Panel.hg_ge c'
    have hgc80 : gc < 80 := hgc ▸ witness1Panel.hg_lt c'
    have hgm1_lt : gc - 1 < 80 := by omega
    unfold canonicalDualQ backwardDoubleSum
    have hrew : ∀ t : Fin 80,
        (if k.val + 2 ≤ t.val then
          ((t.val - k.val - 1 : ℕ) : ℝ) * (weightsCSNT witness1Panel c'.succ t - canonicalDualU 80 gc a_c t) else 0) =
        (if gc ≤ t.val then ((t.val - k.val - 1 : ℕ) : ℝ) * v_c else 0) +
        (if t = ⟨gc - 1, hgm1_lt⟩ then ((gc - 1 - k.val - 1 : ℕ) : ℝ) * (-v_sum - a_c) else 0) := by
      intro t
      by_cases hge : gc ≤ t.val
      · have hkt : k.val + 2 ≤ t.val := by omega
        have hne : t ≠ ⟨gc - 1, hgm1_lt⟩ := fun h => by
          have hv := congrArg Fin.val h; simp only [Fin.val_mk] at hv; omega
        have hu0 : canonicalDualU 80 gc a_c t = 0 := by
          unfold canonicalDualU
          have h0 : t.val ≠ 0 := by omega
          have h1 : t.val ≠ gc - 1 := by omega
          simp [h0, h1]
        simp [hge, hkt, hne, hv_post t hge, hu0]
      · by_cases hgm1 : t = ⟨gc - 1, hgm1_lt⟩
        · rw [hgm1]
          have hkt : k.val + 2 ≤ gc - 1 := by omega
          have hne0 : gc - 1 ≠ 0 := by omega
          have hnge : ¬ gc ≤ gc - 1 := by omega
          simp [hnge, hkt, hv_gm1, canonicalDualU, hne0]
        · have hne1 : t.val ≠ gc - 1 := fun h => hgm1 (Fin.ext h)
          have hlt : t.val < gc - 1 := by omega
          by_cases hkt : k.val + 2 ≤ t.val
          · have hne0 : t.val ≠ 0 := by omega
            simp [hge, hgm1, hkt, hv_pre t hlt, canonicalDualU, hne0, hne1]
          · simp [hge, hgm1, hkt]
    rw [Finset.sum_congr rfl (fun t _ => hrew t), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpost_sum :
        ∑ t : Fin 80, (if gc ≤ t.val then ((t.val - k.val - 1 : ℕ) : ℝ) * v_c else 0) =
        (((80 : ℝ) * 79 - (gc : ℝ) * ((gc : ℝ) - 1)) / 2 - ((k.val : ℝ) + 1) * (80 - (gc : ℝ))) * v_c := by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        if gc ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * v_c else 0)]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : gc ≤ 80)]
      have hzero : ∑ i ∈ Finset.range gc, (if gc ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * v_c else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hlt : ¬ gc ≤ i := not_le.mpr (Finset.mem_range.mp hi)
        simp [hlt]
      rw [hzero, zero_add]
      have hico : ∀ i ∈ Finset.Ico gc 80,
          (if gc ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * v_c else 0) =
          (if k.val + 2 ≤ i then ((i - k.val - 1 : ℕ) : ℝ) * v_c else 0) := by
        intro i hi
        rcases Finset.mem_Ico.mp hi with ⟨hge, _⟩
        have hkt : k.val + 2 ≤ i := by omega
        simp [hge, hkt]
      rw [Finset.sum_congr rfl hico, sum_Ico_bds_const (by omega) (by omega)]
      norm_num
    rw [hpost_sum]
    ring
  fin_cases c
  · exact canonicalDualQ_nonneg_of_ge (weightsCSNT witness1Panel 1) (α 0)
      (fun t ht => by
        rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
            (admissible_csnt witness1Panel).att_unbiased 0 t ht,
            show (0 : Fin 3).succ = (1 : Fin 4) from rfl, witness1_targetWeight_1]
        have hge : 2 ≤ t.val := by simpa [witness1Panel] using ht
        simp [hge]; norm_num) k (by simp [witness1Panel])
  · by_cases hk : 5 ≤ k.val + 2
    · exact canonicalDualQ_nonneg_of_ge (weightsCSNT witness1Panel 2) (α 1)
        (fun t ht => by
          rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
              (admissible_csnt witness1Panel).att_unbiased 1 t ht,
              show (1 : Fin 3).succ = (2 : Fin 4) from rfl, witness1_targetWeight_2]
          have hge : 5 ≤ t.val := by simpa [witness1Panel] using ht
          simp [hge]; norm_num) k hk
    · have hklt : k.val + 2 < 5 := by omega
      have hf := hcsnt_q_formula 1 5 rfl (225 / 126614) (16875 / 126614) (320625 / 253228)
        (fun t ht => by
          rw [(admissible_csnt witness1Panel).att_unbiased 1 t ht,
              show (1 : Fin 3).succ = (2 : Fin 4) from rfl, witness1_targetWeight_2]
          simp [ht])
        (by
          simp only [weightsCSNT, Fin.cases_succ, csntTreated, witness1Panel, witness1_postMass_1]
          norm_num)
        (fun t ht => by
          simp only [weightsCSNT, Fin.cases_succ, csntTreated, witness1Panel]
          have h1 : ¬ 5 ≤ t.val := by omega
          have h2 : t.val ≠ 4 := by omega
          simp [h1, h2]) hklt
      change 0 ≤ canonicalDualQ 80 5 (weightsCSNT witness1Panel (1 : Fin 3).succ) (320625 / 253228) k
      rw [hf]
      have hkv : k.val < 3 := by omega
      interval_cases k.val <;> norm_num
  · by_cases hk : 14 ≤ k.val + 2
    · exact canonicalDualQ_nonneg_of_ge (weightsCSNT witness1Panel 3) (α 2)
        (fun t ht => by
          rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
              (admissible_csnt witness1Panel).att_unbiased 2 t ht,
              show (2 : Fin 3).succ = (3 : Fin 4) from rfl, witness1_targetWeight_3]
          have hge : 14 ≤ t.val := by simpa [witness1Panel] using ht
          simp [hge]; norm_num) k hk
    · have hklt : k.val + 2 < 14 := by omega
      have hf := hcsnt_q_formula 2 14 rfl (1349 / 759684) (14839 / 126614) (994213 / 3291964)
        (fun t ht => by
          rw [(admissible_csnt witness1Panel).att_unbiased 2 t ht,
              show (2 : Fin 3).succ = (3 : Fin 4) from rfl, witness1_targetWeight_3]
          simp [ht])
        (by
          simp only [weightsCSNT, Fin.cases_succ, csntTreated, witness1Panel, witness1_postMass_2]
          norm_num)
        (fun t ht => by
          simp only [weightsCSNT, Fin.cases_succ, csntTreated, witness1Panel]
          have h1 : ¬ 14 ≤ t.val := by omega
          have h2 : t.val ≠ 13 := by omega
          simp [h1, h2]) hklt
      change 0 ≤ canonicalDualQ 80 14 (weightsCSNT witness1Panel (2 : Fin 3).succ) (994213 / 3291964) k
      rw [hf]
      have hkv : k.val < 12 := by omega
      interval_cases k.val <;> norm_num

/-- **Witness 1A (`M = 0`) Exact `CS-NT` Bias:** `51312319 / 822991`. -/
theorem witness1A_csnt_bias :
    worstCaseBias witness1Panel (weightsCSNT witness1Panel) 1 0 = 51312319 / 822991 := by
  let α : Fin 3 → ℝ := ![1874275 / 63307, 320625 / 253228, 994213 / 3291964]
  have hm := witness1CSNT_moments
  rw [worstCaseBias_eq_canonical_quadratic (admissible_csnt witness1Panel) (by norm_num) (by norm_num) α
      (by intro c; fin_cases c <;> simp [α, witness1Panel, hm.1, hm.2.1, hm.2.2.1] <;> norm_num)
      (by intro c; fin_cases c <;> simp [α] <;> norm_num)
      witness1CSNT_canonicalDualQ_nonneg
      (by intro c; fin_cases c <;> simp [witness1Panel] <;> norm_num)]
  rw [Fin.sum_univ_three]
  simp only [witness1Panel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
      show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  rw [hm.1, hm.2.1, hm.2.2.1]
  norm_num

/-- **Witness 1A (`M = 0`) Exact `BJS` Bias:** `1385275460 / 22220757`. -/
theorem witness1A_bjs_bias {W_bjs : Weights witness1Panel} (hBJS : IsBJS witness1Panel W_bjs) :
    worstCaseBias witness1Panel W_bjs 1 0 = 1385275460 / 22220757 := by
  rw [hBJS.unique witness1_isBJS]
  let α : Fin 3 → ℝ := ![1898000 / 63307, 75250 / 63307, 26980 / 22220757]
  have hm := witness1BJS_moments
  rw [worstCaseBias_eq_canonical_quadratic witness1_isBJS.admissible (by norm_num) (by norm_num) α
      (by intro c; fin_cases c <;> simp [α, witness1Panel, hm.1, hm.2.1, hm.2.2.1] <;> norm_num)
      (by intro c; fin_cases c <;> simp [α] <;> norm_num)
      witness1BJS_canonicalDualQ_nonneg
      (by intro c; fin_cases c <;> simp [witness1Panel] <;> norm_num)]
  rw [Fin.sum_univ_three]
  simp only [witness1Panel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
      show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  rw [hm.1, hm.2.1, hm.2.2.1]
  norm_num

/-- **Theorem 2 — Witness 1A (`C = 3, T = 80, M = 0`):**
`WorstCaseBias(BJS) < WorstCaseBias(CS-NT)` strictly. -/
theorem witness1A_bjs_lt_csnt {W_bjs : Weights witness1Panel} (hBJS : IsBJS witness1Panel W_bjs) :
    worstCaseBias witness1Panel W_bjs 1 0 <
    worstCaseBias witness1Panel (weightsCSNT witness1Panel) 1 0 := by
  rw [witness1A_bjs_bias hBJS, witness1A_csnt_bias]
  norm_num

/-- **Witness 1B (`M = 1 / 2000`) Exact `CS-NT` Bias:** `310440744721 / 4937946000`. -/
theorem witness1B_csnt_bias :
    worstCaseBias witness1Panel (weightsCSNT witness1Panel) 1 (1 / 2000) =
      310440744721 / 4937946000 := by
  let α : Fin 3 → ℝ := ![1874275 / 63307, 320625 / 253228, 994213 / 3291964]
  have hm := witness1CSNT_moments
  rw [worstCaseBias_eq_canonical_quadratic (admissible_csnt witness1Panel) (by norm_num) (by norm_num) α
      (by intro c; fin_cases c <;> simp [α, witness1Panel, hm.1, hm.2.1, hm.2.2.1] <;> norm_num)
      (by intro c; fin_cases c <;> simp [α] <;> norm_num)
      witness1CSNT_canonicalDualQ_nonneg
      (by intro c; fin_cases c <;> simp [witness1Panel] <;> norm_num)]
  rw [Fin.sum_univ_three]
  simp only [witness1Panel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
      show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2]
  norm_num

/-- **Witness 1B (`M = 1 / 2000`) Exact `BJS` Bias:** `209535882691 / 3333113550`. -/
theorem witness1B_bjs_bias {W_bjs : Weights witness1Panel} (hBJS : IsBJS witness1Panel W_bjs) :
    worstCaseBias witness1Panel W_bjs 1 (1 / 2000) = 209535882691 / 3333113550 := by
  rw [hBJS.unique witness1_isBJS]
  let α : Fin 3 → ℝ := ![1898000 / 63307, 75250 / 63307, 26980 / 22220757]
  have hm := witness1BJS_moments
  rw [worstCaseBias_eq_canonical_quadratic witness1_isBJS.admissible (by norm_num) (by norm_num) α
      (by intro c; fin_cases c <;> simp [α, witness1Panel, hm.1, hm.2.1, hm.2.2.1] <;> norm_num)
      (by intro c; fin_cases c <;> simp [α] <;> norm_num)
      witness1BJS_canonicalDualQ_nonneg
      (by intro c; fin_cases c <;> simp [witness1Panel] <;> norm_num)]
  rw [Fin.sum_univ_three]
  simp only [witness1Panel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
      show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2]
  norm_num

/-- **Theorem 2 — Witness 1B (`C = 3, T = 80, M = 1/2000`):**
`WorstCaseBias(BJS) < WorstCaseBias(CS-NT)` strictly at strictly positive `M > 0`. -/
theorem witness1B_bjs_lt_csnt {W_bjs : Weights witness1Panel} (hBJS : IsBJS witness1Panel W_bjs) :
    worstCaseBias witness1Panel W_bjs 1 (1 / 2000) <
    worstCaseBias witness1Panel (weightsCSNT witness1Panel) 1 (1 / 2000) := by
  rw [witness1B_bjs_bias hBJS, witness1B_csnt_bias]
  norm_num

end

end EconConjectures.DiD
