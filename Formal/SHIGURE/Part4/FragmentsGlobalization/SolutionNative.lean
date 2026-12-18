import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionFinite
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentFixed

/-! # Realization data for primitive repairs in Theorem 13.3

## Implementation notes

The shape L of the requested diagram is fixed, but can contain
noninvertible arrows. A functor gives all images and their laws. A set
of isomorphism classes of objects alone would not supply this data.
The equality in cut is local. No global realization is required.
-/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite Fragments
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  (h : Filtered c) (S : c.Indexᵒᵖ ⥤ Type t) (L : Cat.{u,u+1})

/-- Each local solution specifies a diagram on the actual fragment.
This includes objects and arrows, and the restriction equation is the
one for the original native interpretation. -/
structure Readings where
  /-- Interpret a solution in the original local semantics. -/
  read (i : c.Index) : S.obj (op i) → (L ⥤ Native (c.piece i))
  /-- Restricting a solution restricts its entire diagram. -/
  cut {i j : c.Index} (a : i ≤ j) (y : S.obj (op j)) :
    read j y ⋙ Selected.modelRestriction (h.mono a) =
      read i (S.map (homOfLE a).op y)

variable {h S L} (d : Readings h S L) (x : S.sections)

/-- The section equations give a strict cone, without choosing
comparison isomorphisms between stage representatives. -/
def Readings.cone : Limits.Cone (diagram h) where
  pt := L
  π :=
    { app := fun i => (d.read i.unop (x.val i)).toCatHom
      naturality := by
        intro i j f
        apply congrArg CategoryTheory.Functor.toCatHom
        exact ((d.cut (leOfHom f.unop) (x.val i)).trans
          (congrArg (d.read j.unop) (x.property f))).symm }

/-- Read back a leg of the cone without any change of carriers. -/
theorem Readings.leg_eq (i : c.Index) :
    leg (d.cone x) i = d.read i (x.val (op i)) := rfl

end SHIGURE.Solutions
