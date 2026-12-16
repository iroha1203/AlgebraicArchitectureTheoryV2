import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverTranslation
import Formal.SHIGURE.Part1.ContextExamples

/-! # Keeping a translation on every patch (Setting 10.1) -/

namespace SHIGURE.SupportCover.Example
open DeclarationContext Chapter3.OmittedLaw SemanticChanges.SetTheory

/-- Two copies of the entire context of the inverse Law. -/
def repeated : DeclarationCover whole where
  Index := Bool
  piece _ := whole
  subset _ := le_rfl
  covers h := ⟨false, h⟩

/-- Ambient support does not suffice: keeping the whole target in one
copy cannot compensate for dropping even the shared sort in the other. -/
theorem translated_contrast :
    Translated repeated (Interpretation.identity presentation.theory) (fun _ => whole) ∧
    ¬ Translated repeated (Interpretation.identity presentation.theory)
      (fun i : Bool => if i then whole else empty presentation) := by
  refine ⟨fun _ => representativeSupported_full _ _, fun h => ?_⟩
  exact Set.notMem_empty _ ((h false).sorts () (Set.mem_univ _))

end SHIGURE.SupportCover.Example
