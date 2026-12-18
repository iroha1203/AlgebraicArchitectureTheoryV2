import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralValid

/-! # Original solution diagrams with parallel maps in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Fragments.General
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Category.{z} c.Index]

/-- Read models and morphisms on each stage. Distinct solution
transitions with the same endpoints need not agree as functions. -/
structure Reading (h : Inclusions c) (S : c.Indexᵒᵖ ⥤ Type t) (L : Cat.{u,u+1}) where
  /-- Actual native interpretation of each solution. -/
  read (i : c.Index) : S.obj (op i) → (L ⥤ Native (c.piece i))
  /-- Every transition is checked. -/
  cut {i j : c.Index} (f : i ⟶ j) (x : S.obj (op j)) :
    read j x ⋙ Selected.modelRestriction (h.along f) = read i (S.map f.op x)

variable {h : Inclusions c} {S : c.Indexᵒᵖ ⥤ Type t} {L : Cat.{u,u+1}}
  (d : Reading h S L) (x : S.sections)

/-- A single section of the entire diagram defines a cone over the
native categories, before using any order on the stages. -/
def Reading.cone : Limits.Cone (models h) where
  pt := L
  π :=
    { app := fun i => (d.read i.unop (x.val i)).toCatHom
      naturality := by
        intro i j f
        apply congrArg Functor.toCatHom
        exact ((d.cut f.unop (x.val i)).trans
          (congrArg (d.read j.unop) (x.property f))).symm }

end SHIGURE.Fragments.General
