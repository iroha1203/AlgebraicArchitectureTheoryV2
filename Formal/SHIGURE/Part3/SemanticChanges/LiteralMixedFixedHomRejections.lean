import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomRecovery
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonModelExamples

/-! # Independent domain, partial-value, and observation failures for actual arrows

Theorem 7.6 reads every actual FixedHom. Consequently the same original raw
first projection cannot be an actual arrow to any of the three independently
changed targets: its actual generated domain, value, or observation Law fails.
These statements concern that specified raw family, not all arrows between
the changed endpoints.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedFixedHomRejections

open CategoryTheory LiteralMixed LiteralMixedLawExamples

/-- The prescribed fixed Bool structure retained by every independently changed target. -/
private abbrev D := NameOnlyBasicExamples.fixedData
/-- The original independent source with proper partial domain. -/
private abbrev A := LiteralMixedPartialExamples.source

/-- An actual FixedHom cannot retain the original projection into the independently empty target domain. -/
theorem no_projection_to_empty_domain :
    ¬ ∃ g : FixedModel.Hom A
        ((ClosedFixedTheory.pullback D arrow).obj (LiteralMixedPartialExamples.target false false id)),
      fromFixedHomMaps arrow D A (LiteralMixedPartialExamples.target false false id) g =
        LiteralMixedPartialExamples.rawH false false id := by
  rintro ⟨g, same⟩
  apply LiteralMixedComparisonModelExamples.bad_domain_not_canonical
  apply (comparisonTheory_holds_iff_primitivePreserves arrow D A
    (LiteralMixedPartialExamples.target false false id) (LiteralMixedPartialExamples.rawH false false id)).mpr
  have preserves := fromFixedHom_preserves arrow D A (LiteralMixedPartialExamples.target false false id) g
  rw [same] at preserves
  exact preserves

/-- The same original raw projection cannot preserve the independently changed partial value, even on the unchanged full domain. -/
theorem no_projection_to_changed_partial_value :
    ¬ ∃ g : FixedModel.Hom A
        ((ClosedFixedTheory.pullback D arrow).obj (LiteralMixedPartialExamples.target true true id)),
      fromFixedHomMaps arrow D A (LiteralMixedPartialExamples.target true true id) g =
        LiteralMixedPartialExamples.rawH true true id := by
  rintro ⟨g, same⟩
  apply LiteralMixedComparisonModelExamples.bad_partial_value_not_canonical
  apply (comparisonTheory_holds_iff_primitivePreserves arrow D A
    (LiteralMixedPartialExamples.target true true id) (LiteralMixedPartialExamples.rawH true true id)).mpr
  have preserves := fromFixedHom_preserves arrow D A (LiteralMixedPartialExamples.target true true id) g
  rw [same] at preserves
  exact preserves

/-- The independently changed observation also prevents this specified raw family from coming from any actual FixedHom. -/
theorem no_projection_to_changed_observation :
    ¬ ∃ g : FixedModel.Hom A
        ((ClosedFixedTheory.pullback D arrow).obj
          (LiteralMixedPartialExamples.target true false (fun _ => false))),
      fromFixedHomMaps arrow D A (LiteralMixedPartialExamples.target true false (fun _ => false)) g =
        LiteralMixedPartialExamples.rawH true false (fun _ => false) := by
  rintro ⟨g, same⟩
  apply LiteralMixedComparisonModelExamples.bad_observation_not_canonical
  apply (comparisonTheory_holds_iff_primitivePreserves arrow D A
    (LiteralMixedPartialExamples.target true false (fun _ => false))
    (LiteralMixedPartialExamples.rawH true false (fun _ => false))).mpr
  have preserves := fromFixedHom_preserves arrow D A
    (LiteralMixedPartialExamples.target true false (fun _ => false)) g
  rw [same] at preserves
  exact preserves

end SHIGURE.SemanticChanges.LiteralMixedFixedHomRejections
