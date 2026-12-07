import Formal.SHIGURE.Part3.SemanticChanges.NativeSetTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMapExamples

/-! # A failing original Set change with independent lawful endpoints -/

namespace SHIGURE.SemanticChanges.NativeSetTotalConsumers

open SetTheory PrimitiveComparisonExamples

/-- Independent lawful endpoints with the wrong original identity H fail actual domain preservation. -/
theorem wrong_domain_no_primitive :
    ¬ ∃ H : PrimitiveModelMap interpretation (model false true) (model false false),
      H.onSort = (fun _ x => x) := by
  rintro ⟨H, same⟩
  apply full_to_restricted_domain_fails
  simpa only [same] using H.preserves


end SHIGURE.SemanticChanges.NativeSetTotalConsumers
