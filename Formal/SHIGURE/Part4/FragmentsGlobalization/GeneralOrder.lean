import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralDiagram

/-! # Transferring cones using reachability in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments.General
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Category.{z} c.Index]

/-- Keep all objects. Only existence of an arrow controls declaration inclusion. -/
def reach (I : Type w) [Category.{z} I] : Preorder I where
  le i j := Nonempty (i ⟶ j)
  le_refl i := ⟨𝟙 i⟩
  le_trans _ _ _ a b := ⟨a.some ≫ b.some⟩

variable [IsFiltered c.Index] (h : Inclusions c)

include h in
/-- Filteredness supplies all common stages for the preorder proof. -/
theorem directed : @Filtered _ _ c (reach c.Index) := by
  letI := reach c.Index
  refine ⟨IsFiltered.nonempty,?_,?_⟩
  · intro i j a
    exact h.along (Classical.choice a)
  · intro i j
    exact ⟨IsFiltered.max i j,⟨IsFiltered.leftToMax i j⟩,⟨IsFiltered.rightToMax i j⟩⟩

/-- A cone for every original arrow gives a cone on the preorder.
Its vertices and its legs, including all their maps, are unchanged. -/
def ordered (s : Limits.Cone (models h)) :
    letI := reach c.Index
    Limits.Cone (diagram (directed h)) := by
  letI := reach c.Index
  refine ⟨s.pt,⟨s.π.app,?_⟩⟩
  intro i j f
  have a : Nonempty (j.unop ⟶ i.unop) := leOfHom f.unop
  exact s.π.naturality a.some.op

end SHIGURE.Fragments.General
