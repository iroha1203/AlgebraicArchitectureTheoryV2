import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearMatrices
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearPrimitiveChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearPrimitiveChangesExamples

/-! # Actual positive and negative points before imposing primitive equations

The universal matrix parametrizes fixed linear families. Primitive preservation
is an additional condition: identity satisfies it, while doubling only the
state fails the original nonlinear quantity even though shared data are fixed.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.UniversalLinearMatrixBasicExamples

open CategoryTheory ActualModelExamples LinearPrimitiveBasicExamples FixedLinearPrimitiveExamples

/-- The universal assignment obtained from the independently given actual identity. -/
def identityPoint : UniversalMatrixVariable (Interpretation.identity theory).onSort
    (fun _ => 1) (fun _ => 1) fixedSorts → ℤ :=
  (universalFixedFamilyEquiv (R := ℤ) fixedSorts fixedRanks ℤ).symm
    ⟨identityChange.val, identity_fixes_shared⟩

/-- The universal construction recovers the whole independent identity family. -/
theorem identityPoint_recovers :
    (universalFixedFamilyEquiv (R := ℤ) fixedSorts fixedRanks ℤ identityPoint).val =
      identityChange.val :=
  congrArg Subtype.val ((universalFixedFamilyEquiv (R := ℤ) fixedSorts fixedRanks ℤ).apply_symm_apply ⟨identityChange.val, identity_fixes_shared⟩)

/-- This positive point preserves all actual primitives at every integer algebra. -/
theorem identityPoint_preserves :
    LinearPreservesAll (Interpretation.identity theory) model model
      (universalFixedFamilyEquiv (R := ℤ) fixedSorts fixedRanks ℤ identityPoint).val := by
  rw [identityPoint_recovers]
  exact identityChange.property

/-- Double only state; parameter and observation-value carriers stay fixed. -/
def stateDoublingFamily : NaturalLinearStateFamily ℤ (Interpretation.identity theory).onSort
    (fun _ => 1) (fun _ => 1) :=
  fun s => match s with
    | .state => doublingFamily .state
    | .parameter => identityChange.val .parameter
    | .value => identityChange.val .value

/-- The negative candidate satisfies every shared identity condition. -/
theorem stateDoubling_fixes : fixesSharedSorts fixedSorts fixedRanks stateDoublingFamily := by
  intro S inst alg s hs x j
  cases s with
  | state => simp [fixedSorts] at hs
  | parameter => rfl
  | value => rfl

/-- The original nonlinear model rejects the state-doubling candidate. -/
theorem stateDoubling_not_preserves :
    ¬ LinearPreservesAll (Interpretation.identity theory) model model stateDoublingFamily := by
  intro preserves
  let h := (preserves ℤ).toModelHom
  let f : model.evaluate ℤ ⟶ model.evaluate ℤ :=
    h ≫ eqToHom (congrArg (fun F : Model theory ⥤ Model theory => F.obj (model.evaluate ℤ))
      (Interpretation.pullback_identity theory))
  apply no_doubling_modelMap
  refine ⟨f, ?_⟩
  intro x j
  simp only [f, Model.comp_apply, Model.eqToHom_apply]
  rfl

/-- The negative candidate is nevertheless a genuine point of the unconstrained matrix space. -/
def doublingPoint : UniversalMatrixVariable (Interpretation.identity theory).onSort
    (fun _ => 1) (fun _ => 1) fixedSorts → ℤ :=
  (universalFixedFamilyEquiv (R := ℤ) fixedSorts fixedRanks ℤ).symm
    ⟨stateDoublingFamily, stateDoubling_fixes⟩

/-- The universal matrix recovers this negative family as well. -/
theorem doublingPoint_recovers :
    (universalFixedFamilyEquiv (R := ℤ) fixedSorts fixedRanks ℤ doublingPoint).val =
      stateDoublingFamily :=
  congrArg Subtype.val ((universalFixedFamilyEquiv (R := ℤ) fixedSorts fixedRanks ℤ).apply_symm_apply ⟨stateDoublingFamily, stateDoubling_fixes⟩)

/-- Imposing primitive equations must exclude an actual point of the matrix space. -/
theorem doublingPoint_not_preserves :
    ¬ LinearPreservesAll (Interpretation.identity theory) model model
      (universalFixedFamilyEquiv (R := ℤ) fixedSorts fixedRanks ℤ doublingPoint).val := by
  rw [doublingPoint_recovers]
  exact stateDoubling_not_preserves

end SHIGURE.PolynomialRealizations.UniversalLinearMatrixBasicExamples
