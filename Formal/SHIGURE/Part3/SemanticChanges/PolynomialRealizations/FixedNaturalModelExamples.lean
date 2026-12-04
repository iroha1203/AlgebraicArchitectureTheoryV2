import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedNaturalModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalRestrictionBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearPrimitiveBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearChangeExamples

/-! # Actual fixed objects and arrows of the nonlinear model

The generic coefficient construction retains the original model and its
identity arrow. The primitive-preserving zero map fails the independently
specified fixed parameter identity, so primitive preservation alone does
not construct an arrow of the fixed-model category.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedNaturalModelExamples

open ActualModelExamples NaturalRestrictionBasicExamples LinearPrimitiveBasicExamples

/-- The general coefficient construction reaches the original fixed model. -/
def fixedModel (U : Type) [CommRing U] [Algebra ℤ U] :
    FixedModel theory parameterNames ((fixedNatural 0).toStructure U) :=
  model.toFixedModel parameterNames fixedRanks (fixedNatural 0) fixed_zero U

/-- The generic and direct constructions give the same actual fixed object. -/
theorem fixedModel_eq_direct (U : Type) [CommRing U] [Algebra ℤ U] :
    fixedModel U = actualFixedModel U := rfl

/-- The semantic identity condition is checked on the actual selected parameter. -/
theorem identity_fixes : fixesSharedSorts (Set.range parameterNames.val.onSort)
    (sharedRankEquality (T := theory) (rank := fun _ => 1) (rankB := fun _ => 1)
      parameterNames fixedRanks fixedRanks) identityChange.val := by
  intro U inst alg s hs x j
  rfl

/-- The original semantic identity constructs an actual Part I fixed-model arrow. -/
def identityFixedHom (U : Type) [CommRing U] [Algebra ℤ U] :
    FixedModel.Hom (fixedModel U) (fixedModel U) :=
  identityChange.toFixedModelHom parameterNames fixedRanks fixedRanks (fixedNatural 0)
    fixed_zero fixed_zero identity_fixes U

/-- Forgetting fixed data recovers the original identity map on every carrier. -/
theorem identityFixedHom_apply (U : Type) [CommRing U] [Algebra ℤ U]
    (s : SortName) (x : Fin 1 → U) :
    (identityFixedHom U).modelHom.hom.onSort s x = x := by
  change (identityChange.realModelHom U).hom.onSort s x = x
  rw [NaturalLinearPrimitiveChange.realModelHom_apply]
  rfl

/-- A primitive-preserving zero map is excluded by the fixed parameter condition. -/
theorem zero_not_fixes : ¬ fixesSharedSorts (Set.range parameterNames.val.onSort)
    (sharedRankEquality (T := theory) (rank := fun _ => 1) (rankB := fun _ => 1)
      parameterNames fixedRanks fixedRanks) LinearChangeExamples.zeroFamily := by
  intro same
  have point := same ℤ .parameter ⟨(), rfl⟩ (fun _ => 1) 0
  exact LinearChangeExamples.zeroFamily_parameter_ne_identity point

end SHIGURE.PolynomialRealizations.FixedNaturalModelExamples
