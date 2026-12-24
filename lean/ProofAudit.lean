import EconConjectures

/-!
# Campaign ECON-004: Automated Axiom Audit (`ProofAudit.lean`)

Prints the exact Lean kernel axiom dependencies for every main theorem of Campaign ECON-004.
Audited automatically by `scripts/verify_lean.sh`, which fails if any non-standard axiom
(including `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom) appears.
Allowed standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

-- Core structural & BJS BLUE uniqueness theorems (`Defs.lean`)
#print axioms EconConjectures.DiD.IsBJS.variance_le
#print axioms EconConjectures.DiD.IsBJS.unique
#print axioms EconConjectures.DiD.admissible_csnt

-- General symbolic theorems (`Theorems.lean`)
#print axioms EconConjectures.DiD.admissible_minimaxBias
#print axioms EconConjectures.DiD.lemma1_cohort_weak_duality
#print axioms EconConjectures.DiD.lemma1_weak_duality
#print axioms EconConjectures.DiD.proposition1_curvature_floor
#print axioms EconConjectures.DiD.proposition1_minimaxBias_attains
#print axioms EconConjectures.DiD.proposition1_zero_eps_collapse
#print axioms EconConjectures.DiD.theorem1_nonpos_preweight_dominance
#print axioms EconConjectures.DiD.theorem1_c1_bjs_strict
#print axioms EconConjectures.DiD.worstCaseBias_eq_canonical_quadratic

-- Exact-rational counterexample certificates (`Counterexamples.lean`)
#print axioms EconConjectures.DiD.witness3_csnt_bias
#print axioms EconConjectures.DiD.witness3_csnyt_bias
#print axioms EconConjectures.DiD.witness3_csnyt_lt_csnt
#print axioms EconConjectures.DiD.witness1_isBJS
#print axioms EconConjectures.DiD.witness1A_csnt_bias
#print axioms EconConjectures.DiD.witness1A_bjs_bias
#print axioms EconConjectures.DiD.witness1A_bjs_lt_csnt
#print axioms EconConjectures.DiD.witness1B_csnt_bias
#print axioms EconConjectures.DiD.witness1B_bjs_bias
#print axioms EconConjectures.DiD.witness1B_bjs_lt_csnt
