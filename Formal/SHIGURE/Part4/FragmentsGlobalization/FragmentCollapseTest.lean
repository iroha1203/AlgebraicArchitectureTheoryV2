import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentMatch
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentStageTest

/-! # A noninvertible arrow in the limit of Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw
namespace Test

attribute [local instance] familyOrder

/-- The collapse regarded as an arrow of the ordinary theory. -/
def close := (Selected.readFunctor withoutLaw).map collapse

/-- A strict retraction detects invertibility on all arrows. -/
private theorem detect {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (G : D ⥤ C) (e : F ⋙ G = 𝟭 C)
    {a b : C} (f : a ⟶ b) (h : IsIso (F.map f)) : IsIso f := by
  have k : IsIso ((F ⋙ G).map f) := G.map_isIso _
  rw [e] at k
  exact k

/-- This arrow survives in the limit and remains noninvertible there. -/
theorem survives :
    ¬ IsIso ((comparison (matched directed) (matchedLimit directed)).hom.toFunctor.map close) := by
  rw [matched_hom]
  intro h
  have a := detect family.ordinaryRead family.ordinaryGlue family.ordinaryRead_comp_glue close h
  have b := detect (Selected.readFunctor withoutLaw) (Selected.writeFunctor withoutLaw)
    (Selected.read_comp_write withoutLaw) collapse a
  have e : collapse ≫ collapse = collapse := by
    apply Models.hom_ext
    intro s hs x
    rfl
  exact collapse_ne_id ((cancel_mono collapse).mp (e.trans (Category.id_comp _).symm))

end Test

end SHIGURE.Fragments
