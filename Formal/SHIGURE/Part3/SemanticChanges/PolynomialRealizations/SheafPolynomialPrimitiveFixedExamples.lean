import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveComparisonEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveStrictEndpointEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeOriginalExamples

/-! # Admission and strict comparisons of the original polynomial sheaf changes -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FramedModeOriginalExamples.MergedSort

open AlgebraicGeometry CategoryTheory LocallyFreePolynomialModels
open LocallyFreePolynomialModels.PrimitiveSheafChange
open ActualModelExamples SheafPolynomialQuadraticExamples SheafInterpretationExamples

/-- Package the given merged collapse and quadratic target to check preservation on tests for
Construction 7.5. -/
private abbrev primitiveCollapse : PrimitiveSheafChange base mergedInterpretation :=
  ⟨mergedPulled, quadratic, PrimitiveStateMap.ofHom mergedCollapse⟩

/-- The original merged-sort collapse satisfies the translated equations of Construction 7.5. -/
theorem collapse_preservesOnTests :
    PreservesOnTests mergedInterpretation mergedPulled quadratic mergedCollapse.onSort :=
  primitiveCollapse.state.preserves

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

namespace SHIGURE.PolynomialRealizations.SheafInterpretationExamples

open CategoryTheory ActualModelExamples LocallyFreePolynomialModels

/-- The original invalid rectangular carrier family fails the admission predicate of Construction 7.5. -/
theorem rectangularRawMaps_not_preservesOnTests :
    ¬ PreservesOnTests (Interpretation.identity theory) quadratic rectangular
      SheafPolynomialPreservationExamples.rectangularRawMaps := by
  intro preserves
  let H : PrimitiveStateMap (Interpretation.identity theory) quadratic rectangular :=
    ⟨SheafPolynomialPreservationExamples.rectangularRawMaps, preserves⟩
  exact rectangularRawMaps_noInterpretedHom ⟨H.toHom, rfl⟩

end SHIGURE.PolynomialRealizations.SheafInterpretationExamples
