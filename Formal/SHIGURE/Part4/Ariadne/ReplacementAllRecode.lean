import Formal.SHIGURE.Part4.Ariadne.ReplacementPairInverse
import Formal.SHIGURE.Part4.Ariadne.ReplacementAllMark

/-! # Recovering a strict pair from shared readings in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory StrictPair
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {J : Type w} [Groupoid.{t} J]
  {B : Type a} [Groupoid.{b} B] {D : Type c} [Groupoid.{d} D]
  (β : I ⥤ B) (γ : J ⥤ B) (P : Set I) (Q : Set J)

/-- Both projections are retained by a faithful reading injective on objects.
The two inverse laws hold strictly. -/
def recode (M : B ⥤ D) [M.Faithful] (h : Function.Injective M.obj) :
    Pair β γ P Q ≌ Pair (β ⋙ M) (γ ⋙ M) P Q :=
  let F := mark β γ P Q M
  let i := mark_objects β γ P Q M h
  let p := mark_arrows β γ P Q M
  CategoryTheory.Equivalence.mk F (inverse F i p) (eqToIso (project_inverse F i p).symm)
    (eqToIso (inverse_project F i p))

end SHIGURE.Ariadne.Replacement
