import Formal.SHIGURE.Part4.HomologicalFoundations.TransSequence

/-! # Two successive variables distinguish all three terms in C.1 -/

namespace SHIGURE.Transitivity
open TensorProduct KaehlerDifferential MvPolynomial
variable (k ι A : Type*) [CommRing k] [CommRing A] [Nontrivial A]

/-- Differentials of variables survive any nonzero coefficient algebra. -/
theorem variable_ne_zero [Algebra (MvPolynomial ι k) A] (i : ι) :
    (1 : A) ⊗ₜ[MvPolynomial ι k] D k (MvPolynomial ι k) (X i) ≠ 0 := by
  simpa only [Module.Basis.baseChange_apply, mvPolynomialBasis_apply] using
    ((mvPolynomialBasis k ι).baseChange A).ne_zero i

/-- In a polynomial ring with two successive groups of variables, the
differential of a first variable survives in the middle but dies on
projection, and a second variable has nonzero projection. -/
theorem successive_variables (τ : Type*) (i : ι) (j : τ)
    [Algebra (MvPolynomial ι k) A] [Algebra (MvPolynomial τ (MvPolynomial ι k)) A]
    [IsScalarTower (MvPolynomial ι k) (MvPolynomial τ (MvPolynomial ι k)) A] :
    let P := MvPolynomial ι k
    let Q := MvPolynomial τ P
    let dx := (1 : A) ⊗ₜ[Q] D k Q (algebraMap P Q (X i))
    let dy := (1 : A) ⊗ₜ[Q] D k Q (X j)
    dx ≠ 0 ∧ toRelative k P Q A dx = 0 ∧ toRelative k P Q A dy ≠ 0 := by
  dsimp only
  obtain ⟨hinj, hex, _⟩ := forms_short_exact k (MvPolynomial ι k) A τ
  rw [← fromBase_tmul, toRelative_tmul]
  exact ⟨(map_ne_zero_iff _ hinj).mpr (variable_ne_zero k ι A i),
    hex.apply_apply_eq_zero _, variable_ne_zero _ τ A j⟩

end SHIGURE.Transitivity
