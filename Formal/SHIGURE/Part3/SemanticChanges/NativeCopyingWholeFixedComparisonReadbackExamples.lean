import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingWholeFixedComparisonExamples
import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedQuotientInterpretations

/-! # Fixed native readback of the concrete whole copying comparisons -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingWholeFixedComparisonExamples

open CategoryTheory CopyingTheory PrimitiveComparisonExamples CopyingPrimitiveExamples
open CopyingTheory.FixedExamples

/-- Both comparisons use the original identity theory maps at their endpoints. -/
private theorem sharedTriangle_identity :
    PreservesSharedTheoryTriangle (Theory.ofInterpretation (Interpretation.identity theory))
      valueNames valueNames :=
  Category.comp_id _

/-- The actual pullback of the native fixed source under its original theory comparison. -/
def sourcePullback :=
  fixedQuotientEndpoint (i := Interpretation.identity theory) sharedTriangle_identity fixedSource

/-- The actual pullback of the native fixed target under its original theory comparison. -/
def targetPullback :=
  fixedQuotientEndpoint (i := Interpretation.identity theory) sharedTriangle_identity valueEndpoint

/-- The positive total comparison's source component is admitted as a genuine
isomorphism of fixed copying models. -/
def positiveSourceFixed : fixedSource ≅ sourcePullback :=
  (FixedCopyingModel.fixedIsoEquiv fixedSource sourcePullback).symm
    ⟨positiveComparison.val.source.stateIso,
      (HasSharedIdentity.iff_fixes fixedSource sourcePullback
        positiveComparison.val.source.stateIso.hom).mp positiveComparison_fixesShared.1⟩

/-- The positive total comparison's separate target component is admitted in
the original fixed target category. -/
def positiveTargetFixed : valueEndpoint ≅ targetPullback :=
  (FixedCopyingModel.fixedIsoEquiv valueEndpoint targetPullback).symm
    ⟨positiveComparison.val.target.stateIso,
      (HasSharedIdentity.iff_fixes valueEndpoint targetPullback
        positiveComparison.val.target.stateIso.hom).mp positiveComparison_fixesShared.2⟩

/-- Evaluating the two independently recovered fixed isomorphisms returns
both whole original state isomorphisms, including their inverse maps. -/
theorem positive_fixed_readback_whole :
    (FixedCopyingModel.forget (S := theory) (X := base)
      (names := valueNames) (data := valueData)).mapIso
        (X := fixedSource) (Y := sourcePullback) positiveSourceFixed =
        positiveComparison.val.source.stateIso ∧
      (FixedCopyingModel.forget (S := theory) (X := base)
        (names := valueNames) (data := valueData)).mapIso
          (X := valueEndpoint) (Y := targetPullback) positiveTargetFixed =
        positiveComparison.val.target.stateIso :=
  ⟨congrArg Subtype.val ((FixedCopyingModel.fixedIsoEquiv fixedSource sourcePullback).apply_symm_apply
      ⟨positiveComparison.val.source.stateIso,
        (HasSharedIdentity.iff_fixes fixedSource sourcePullback
          positiveComparison.val.source.stateIso.hom).mp positiveComparison_fixesShared.1⟩),
    congrArg Subtype.val ((FixedCopyingModel.fixedIsoEquiv valueEndpoint targetPullback).apply_symm_apply
      ⟨positiveComparison.val.target.stateIso,
        (HasSharedIdentity.iff_fixes valueEndpoint targetPullback
          positiveComparison.val.target.stateIso.hom).mp positiveComparison_fixesShared.2⟩)⟩

/-- No actual fixed source isomorphism evaluates to the source of the lawful
whole comparison that moves the shared value. -/
theorem negative_fixed_readback_impossible :
    ¬ ∃ e : fixedSource ≅ sourcePullback,
      (FixedCopyingModel.forget (S := theory) (X := base)
        (names := valueNames) (data := valueData)).mapIso
          (X := fixedSource) (Y := sourcePullback) e =
        negativeComparison.val.source.stateIso := by
  rintro ⟨e, same⟩
  have fixed := ((FixedCopyingModel.fixedIsoEquiv fixedSource sourcePullback) e).property
  change FixedCopyingModel.FixesCarriers fixedSource sourcePullback
    ((FixedCopyingModel.forget (S := theory) (X := base)
        (names := valueNames) (data := valueData)).mapIso
          (X := fixedSource) (Y := sourcePullback) e).hom at fixed
  rw [same] at fixed
  exact negativeComparison_not_fixed
    ((HasSharedIdentity.iff_fixes fixedSource sourcePullback
      negativeComparison.val.source.stateIso.hom).mpr fixed)

end SHIGURE.SemanticChanges.NativeCopyingWholeFixedComparisonExamples
