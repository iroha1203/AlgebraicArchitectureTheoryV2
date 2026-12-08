import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveComparisonEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveStrictEndpointEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeOriginalExamples

/-! # Strict comparison of the original merged-sort collapse and identity -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FramedModeOriginalExamples.MergedSort

open AlgebraicGeometry CategoryTheory LocallyFreePolynomialModels
open LocallyFreePolynomialModels.PrimitiveSheafChange
open ActualModelExamples SheafPolynomialQuadraticExamples SheafInterpretationExamples

private abbrev primitiveCollapse : PrimitiveSheafChange base mergedInterpretation :=
  ⟨mergedPulled, quadratic, PrimitiveStateMap.ofHom mergedCollapse⟩

/-- The fixed-interpretation equivalence recovers the original native Hom and the complete raw object. -/
theorem collapse_fixedInterpretation_roundtrip :
    let equivalence := comparisonEquivalence base mergedInterpretation
    (equivalence.functor.obj primitiveCollapse).of.hom = mergedCollapse ∧
      equivalence.inverse.obj (equivalence.functor.obj primitiveCollapse) = primitiveCollapse :=
  ⟨PrimitiveStateMap.toHom_ofHom mergedCollapse, ofComma_toComma primitiveCollapse⟩

/-- Projection to the original state excludes a comparison over both endpoint identities. -/
theorem collapse_identity_no_strict_comparison :
    IsEmpty (strictEndpointObject (i := mergedInterpretation) (B := quadratic) mergedCollapse ⟶
      strictEndpointObject (i := mergedInterpretation) (B := quadratic) (𝟙 mergedPulled)) := by
  refine ⟨fun f => ?_⟩
  have equal := strictEndpointHom_invariant f
  rw [strictEndpointHom_strictEndpointObject, strictEndpointHom_strictEndpointObject] at equal
  let eval := evaluate (T := mergedTheory) base (𝟙 base)
  have projected := congrArg (fun h : mergedPulled ⟶ mergedPulled =>
    (eval.map h).hom.onSort SortName.state) equal
  have identityInjective : Function.Injective ((eval.map (𝟙 mergedPulled)).hom.onSort SortName.state) := by
    rw [eval.map_id]
    exact fun _ _ same => same
  have collapseInjective : Function.Injective ((eval.map mergedCollapse).hom.onSort SortName.state) :=
    Eq.mp (congrArg Function.Injective projected.symm) identityInjective
  exact collapse_native_not_injective collapseInjective

end SHIGURE.PolynomialRealizations.FramedModeOriginalExamples.MergedSort
