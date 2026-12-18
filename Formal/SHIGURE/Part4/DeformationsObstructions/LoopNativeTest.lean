import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeView
import Formal.SHIGURE.Part1.ContextExamples

/-! # A split declaration cover in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw
namespace Native.Test

/-- The primitive-only model on the union of the two operation contexts. -/
def both : Core (Models withoutLaw) := ⟨primitiveModel⟩

/-- The two single-operation models are the prescribed local objects. -/
def identify : Identification (diagram primitiveCover localModel) both :=
  fun i => .mk (eqToIso ((primitiveModel_restrict i).trans
    (Models.restrict_id (localModel i)).symm))

/-- An endomorphism of the global model need not be a global arrow
of the groupoid, even when it descends as a structure map. -/
theorem excludes : ¬ ∃ f : both ⟶ both, f.iso.hom = collapse := by
  rintro ⟨f,h⟩
  have e : collapse ≫ collapse = collapse := by
    apply Models.hom_ext
    intro s hs x
    rfl
  have g : IsIso collapse := h ▸ (inferInstance : IsIso f.iso.hom)
  exact collapse_ne_id ((cancel_mono collapse).mp (e.trans (Category.id_comp _).symm))

end Native.Test

end SHIGURE.Banded.Loop
