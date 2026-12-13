import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearPrimitiveChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearChangeExamples

/-! # Fixed shared sorts in Theorem 7.8

Identity and zero separate primitive preservation from fixedness.
The finite-field case tests the all-algebra condition.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory

namespace FixedLinearPrimitiveExamples

open ActualModelExamples LinearChangeExamples LinearPrimitiveBasicExamples

/-- The shared parameter and observation-value sorts of the actual nonlinear model. -/
def fixedSorts : Set SortName := {.parameter, .value}

/-- The shared carriers have the same chosen rank at both endpoints. -/
def fixedRanks : ∀ s ∈ fixedSorts,
    (fun _ : SortName => 1) ((Interpretation.identity theory).onSort s) =
      (fun _ : SortName => 1) s := fun _ _ => rfl

/-- The actual independent identity change satisfies the additional fixed-data condition. -/
theorem identity_fixes_shared : fixesSharedSorts fixedSorts fixedRanks identityChange.val := by
  intro S inst alg s hs x j
  rfl

/-- All primitive equations may hold while the shared fixed-data condition fails. -/
theorem zero_not_fixes_shared : ¬ fixesSharedSorts fixedSorts fixedRanks zeroFamily := by
  intro same
  have point := same ℤ .parameter (by simp [fixedSorts]) (fun _ => 1) 0
  exact zeroFamily_parameter_ne_identity point

/-- The corresponding extracted matrix condition has a genuine positive instance. -/
theorem identity_fixed_matrices : fixedMatrices fixedSorts fixedRanks identityChange.val.matrices :=
  (fixesSharedSorts_iff_fixedMatrices fixedSorts fixedRanks identityChange.val).1
    identity_fixes_shared

/-- The primitive-preserving zero family supplies a negative matrix instance as well. -/
theorem zero_not_fixed_matrices : ¬ fixedMatrices fixedSorts fixedRanks zeroFamily.matrices := by
  intro same
  exact zero_not_fixes_shared
    ((fixesSharedSorts_iff_fixedMatrices fixedSorts fixedRanks zeroFamily).2 same)

/-- The full inverse correspondence constructs a fixed coefficient solution from the actual identity. -/
def identityCoefficientChange :
    FixedLinearMatrixChange (Interpretation.identity theory) model model fixedSorts fixedRanks :=
  (fixedLinearChangeMatrixEquiv (Interpretation.identity theory) model model fixedSorts
    fixedRanks).symm ⟨identityChange, identity_fixes_shared⟩

/-- The coefficient solution recovers the entire original independent fixed semantic change. -/
theorem identityCoefficientChange_recovers :
    fixedLinearChangeMatrixEquiv (Interpretation.identity theory) model model fixedSorts
      fixedRanks identityCoefficientChange = ⟨identityChange, identity_fixes_shared⟩ :=
  (fixedLinearChangeMatrixEquiv (Interpretation.identity theory) model model fixedSorts
    fixedRanks).apply_symm_apply _

/-- This roundtrip retains the actual model's identity value at every algebra and sort. -/
theorem identityCoefficientChange_modelHom_apply
    (S : Type) [CommRing S] [Algebra ℤ S] (s : SortName) (x : Fin 1 → S) :
    (((fixedLinearChangeMatrixEquiv (Interpretation.identity theory) model model fixedSorts
      fixedRanks identityCoefficientChange).val).toModelHom S).hom.onSort s x = x := by
  rw [identityCoefficientChange_recovers]
  rfl

/-- The all-coefficient solution condition rejects the identity that works only on base-field points. -/
theorem finiteFieldIdentity_not_coeff_zero :
    ¬ ((∀ f j d, MvPolynomial.coeff d (totalLinearResidual (Interpretation.identity unaryTheory)
        squareModel identityModel (identityLinearStateFamily (ZMod 2) (fun _ => 1)).matrices
          f j) = 0) ∧
      (∀ q j d, MvPolynomial.coeff d (quantityLinearResidual (Interpretation.identity unaryTheory)
        squareModel identityModel (identityLinearStateFamily (ZMod 2) (fun _ => 1)).matrices
          q j) = 0)) := by
  intro zero
  have preserves := (linearPreservesAll_iff_coeff_zero (Interpretation.identity unaryTheory)
    squareModel identityModel (identityLinearStateFamily (ZMod 2) (fun _ => 1)).matrices).2 zero
  rw [NaturalLinearStateFamily.toNatural_matrices] at preserves
  exact identity_not_preserves_all preserves

end FixedLinearPrimitiveExamples
end SHIGURE.PolynomialRealizations
