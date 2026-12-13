import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingChosenComparisonCarriers

/-! # A chosen Copying comparison admitted and rejected by the fixed equivalence -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory SetTheory
open NativeCopyingTotalConsumers CopyingTheory.FixedExamples
open CopyingPrimitiveExamples CopyingFixedComparisonFixture CopyingFixedChosenComparisonFixture

/-- Functoriality at the identity index supplies the shared theory triangle required at both
endpoints in Construction 7.5. -/
private theorem chosenIdentityTriangle :
    PreservesSharedTheoryTriangle
      ((chosen.restrictedTheoryFunctor ctx.val ctx.property).map (𝟙 point))
      (names point) (names point) := by
  change (names point).val.ambientHom ≫
    (chosen.restrictedTheoryFunctor ctx.val ctx.property).map (𝟙 point) = (names point).val.ambientHom
  rw [(chosen.restrictedTheoryFunctor ctx.val ctx.property).map_id point]
  change (names point).val.ambientHom ≫ 𝟙 selectedTheory = (names point).val.ambientHom
  exact CategoryTheory.Category.comp_id ((names point).val.ambientHom)

/-- Both complete endpoint comparisons fix the named shared vocabulary
and the original specified value sheaf. -/
theorem positive_allEndpointsFixShared :
    AllEndpointsFixShared chosen names positiveData := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change PreservesSharedTheoryTriangle
      ((chosen.restrictedTheoryFunctor ctx.val ctx.property).map positiveData.val.source.theoryIso.hom)
      (names point) (names point)
    rw [positiveSourceTheory]
    exact chosenIdentityTriangle
  · intro s
    refine ⟨rfl, ?_⟩
    exact (positiveSource ((names point).val.onSort s)).trans (copiedStateFlip_fixes s)
  · change PreservesSharedTheoryTriangle
      ((chosen.restrictedTheoryFunctor ctx.val ctx.property).map positiveData.val.target.theoryIso.hom)
      (names point) (names point)
    rw [positiveTargetTheory]
    exact chosenIdentityTriangle
  · intro s
    exact ⟨rfl, positiveTarget ((names point).val.onSort s)⟩

/-- The same native chosen arrow has a lawful comparison that moves the
original shared true section and therefore fails the fixed predicate. -/
theorem negative_not_allEndpointsFixShared :
    ¬ AllEndpointsFixShared chosen names negativeData := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  intro fixed
  obtain ⟨p, component⟩ := fixed.1.2 PUnit.unit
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

/-- Fix both original reducts and the whole arrow as the domain of the Theorem 7.6 comparison test.
-/
private abbrev FixedComparisons :=
  FixedNativeComparison chosen names sourceReduct targetReduct sourceReduct targetReduct
    wholeHom wholeHom

/-- Restrict automorphisms of the whole arrow to those fixing all shared endpoints for the target of
the Theorem 7.6 test. -/
private abbrev AdmittedIsomorphisms :=
  {e : Arrow.mk wholeHom ≅ Arrow.mk wholeHom //
    AllEndpointsFixShared chosen names
      (TotalComparison.ofArrowIso (F := row) (h := wholeHom) (h' := wholeHom) e)}

/-- Specialize Theorem 7.6 to the chosen context and original reducts to reconstruct fixed
comparisons from admitted squares. -/
private def classify : FixedComparisons ≃ AdmittedIsomorphisms :=
  fixedNativeComparisonArrowIsoEquiv (U := ctx) (R := op base)
    chosen names sourceReduct targetReduct sourceReduct targetReduct wholeHom wholeHom

/-- Use the endpoint proofs for the state flip to supply the automorphism whose round trip tests
Theorem 7.6. -/
private def positiveAdmitted : AdmittedIsomorphisms :=
  ⟨positiveIso, positive_allEndpointsFixShared⟩

/-- Recover the actual positive fixed comparison using the new
chosen-context equivalence on the independent native endpoint models. -/
def positiveReadback : FixedComparisons :=
  classify.symm positiveAdmitted

/-- Evaluation returns the original complete positive isomorphism,
including both endpoint inverses in the chosen total arrow category. -/
theorem positive_roundtrip :
    (classify positiveReadback).val = positiveIso :=
  congrArg (fun e : AdmittedIsomorphisms => e.val) (classify.apply_symm_apply positiveAdmitted)

/-- The lawful comparison that changes the shared value has no fixed
preimage under that same chosen-context equivalence. -/
theorem negative_has_no_fixed_preimage :
    ¬ ∃ c : FixedComparisons, (classify c).val = negativeIso := by
  rintro ⟨c, same⟩
  have admitted := (classify c).property
  rw [same] at admitted
  exact negative_not_allEndpointsFixShared admitted

end SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples
