import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeSupports
import Formal.SHIGURE.Part1.ContextExamples

/-! # Support of the inverse-Law presentation

The identity fits the full context. The empty context omits the required sort.
-/

namespace SHIGURE.SemanticChanges.SetTheory
open SHIGURE.DeclarationContext

/-- The actual required-inverse-Law presentation has a supported identity representative. -/
theorem inverseLaw_identity_supported :
    RepresentativeSupported (Interpretation.identity Chapter3.OmittedLaw.presentation.theory)
      Chapter3.OmittedLaw.whole Chapter3.OmittedLaw.whole :=
  representativeSupported_full _ _

/-- Removing even the shared sort rejects the original representative. -/
theorem inverseLaw_identity_not_supported_empty :
    ¬ RepresentativeSupported (Interpretation.identity Chapter3.OmittedLaw.presentation.theory)
      Chapter3.OmittedLaw.whole (empty Chapter3.OmittedLaw.presentation) := by
  intro h
  exact Set.notMem_empty _ (h.sorts () (Set.mem_univ _))

/-- The same presentation has an actual set-valued model of its required Law. -/
noncomputable def inverseLaw_selectedModel :
    Model (DeclarationContext.Selected.theory Chapter3.OmittedLaw.whole) :=
  (DeclarationContext.Selected.readFunctor _).obj Chapter3.OmittedLaw.fullModel
end SHIGURE.SemanticChanges.SetTheory
