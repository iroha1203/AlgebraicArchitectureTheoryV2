import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeExamples

/-! # Fixedness tests on the chosen Copying comparison over Spec ℤ

API examples for fixed reducts in Construction 7.5 and Theorem 7.6.
The variable and shared Boolean sorts have independent symmetries.
Only one of these is allowed to move under a fixed comparison.

## Implementation notes

The same native change admits two comparisons. Flipping the variable state
preserves the shared value, while flipping the value changes its true section.
Changing the prescribed sheaf separately tests fixedness of the object.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory
open NativeCopyingTotalConsumers CopyingTheory.FixedExamples
open CopyingPrimitiveExamples CopyingFixedChosenComparisonFixture

/-- API example for Construction 7.5 and Theorem 7.6 (fixed reducts).
The positive source comparison preserves the shared value component. -/
theorem positive_fixesShared :
    FixesShared chosen names positiveData.val.source.toHom :=
  positive_allEndpointsFixShared.1.2

/-- API example for Construction 7.5 and Theorem 7.6 (fixed reducts).
The negative source comparison sends the shared true section to false. -/
theorem negative_not_fixesShared :
    ¬ FixesShared chosen names negativeData.val.source.toHom := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  intro fixed
  obtain ⟨p, component⟩ := fixed PUnit.unit
  change negativeData.val.source.stateIso.hom.hom.onSort valueSort = eqToHom p at component
  have wrong : Copying.constantCarrierMap base Bool.not = 𝟙 (Copying.constantCarrier base Bool) :=
    negativeSource.symm.trans (component.trans (eqToHom_refl _ p))
  have observed := congrArg
    (fun f : Copying.constantCarrier base Bool ⟶ Copying.constantCarrier base Bool =>
      f.val.app (op (Over.mk (𝟙 base))) (Copying.nativeState base (Over.mk (𝟙 base)) true)) wrong
  change Copying.nativeState base (Over.mk (𝟙 base)) false =
    Copying.nativeState base (Over.mk (𝟙 base)) true at observed
  exact Bool.false_ne_true
    (congrArg (fun a : LocallyConstant base Bool => a (Classical.choice inferInstance)) observed)

/-- API example for Construction 7.5 and Theorem 7.6 (fixed reducts).
The actual source endpoint has both the shared triangle and the fixed state. -/
theorem positive_endpointFixesShared :
    EndpointFixesShared chosen names positiveData.val.source :=
  positive_allEndpointsFixShared.1

/-- API example for Construction 7.5 and Theorem 7.6 (fixed reducts).
The source endpoint already fails before examining the target. -/
theorem negative_not_endpointFixesShared :
    ¬ EndpointFixesShared chosen names negativeData.val.source :=
  fun h => negative_not_fixesShared h.2

/-- API example for Construction 7.5 and Theorem 7.6 (fixed reducts).
The two comparison legs fix the actual shared carriers. -/
theorem positive_comparisonFixesShared :
    ComparisonFixesShared chosen names positiveData :=
  ⟨positive_fixesShared, positive_allEndpointsFixShared.2.2⟩

/-- API example for Construction 7.5 and Theorem 7.6 (fixed reducts).
The two-leg carrier condition fails at its source. -/
theorem negative_not_comparisonFixesShared :
    ¬ ComparisonFixesShared chosen names negativeData :=
  fun h => negative_not_fixesShared h.1

/-- API example for Construction 7.5 and Theorem 7.6 (fixed reducts).
The source of the positive comparison is itself a fixed horizontal arrow. -/
theorem positive_fixedHorizontal :
    FixedHorizontal chosen names positiveData.val.source.toHom :=
  ⟨positive_endpointFixesShared.1, positive_fixesShared⟩

/-- API example for Construction 7.5 and Theorem 7.6 (fixed reducts).
The corresponding negative comparison leg fails the horizontal test. -/
theorem negative_not_fixedHorizontal :
    ¬ FixedHorizontal chosen names negativeData.val.source.toHom :=
  fun h => negative_not_fixesShared h.2

/-- Fixture for Construction 7.5 and Theorem 7.6 (fixed reducts).
The same shared vocabulary with the empty carrier in place of Bool. -/
def emptyValueData : SheafStructure valueSignature (Scheme.zariskiTopology.over base) where
  carrier _ := Copying.constantCarrier base Empty
  total e := nomatch e
  relation e := nomatch e
  partialDomain e := nomatch e
  partialValue e := nomatch e
  quantity e := nomatch e

/-- API example for Construction 7.5 and Theorem 7.6 (fixed reducts).
The original source in sourceReduct has a global true section. The
empty carrier on the nonempty base cannot receive this section. -/
theorem source_not_emptyReduct :
    ¬ HasFixedReduct chosen names emptyValueData source := by
  intro wrong
  have same : valueData = emptyValueData := Eq.trans (Eq.symm sourceReduct) wrong
  have sections := congrArg
    (fun D : SheafStructure valueSignature (Scheme.zariskiTopology.over base) =>
      (D.carrier PUnit.unit).val.obj (op (Over.mk (𝟙 base)))) same
  let x : LocallyConstant base Empty :=
    cast sections (Copying.nativeState base (Over.mk (𝟙 base)) true)
  exact Empty.elim (x (Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum ℤ)))))

end SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples
