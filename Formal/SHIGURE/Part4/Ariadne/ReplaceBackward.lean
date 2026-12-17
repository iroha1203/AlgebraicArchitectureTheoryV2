import Formal.SHIGURE.Part4.Ariadne.ReplaceData

/-! # The reverse comparison of Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Replace
open CategoryTheory Limits
universe u v w t a b c d
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} (F : I ≌ I') (α : F.functor ⋙ β' ≅ β) (γ : J ⥤ B)

/-- The inverse internal equivalence compares the shared objects by
undoing the given isomorphism and then applying the counit. -/
def reverseIso (α : F.functor ⋙ β' ≅ β) : F.inverse ⋙ β ≅ β' :=
  Functor.isoWhiskerLeft F.inverse α.symm ≪≫
    (Functor.associator F.inverse F.functor β').symm ≪≫
    Functor.isoWhiskerRight F.counitIso β' ≪≫ Functor.leftUnitor β'

/-- Theorem 11.9. The return functor also leaves the exterior fixed. -/
def backward : CategoricalPullback β' γ ⥤ CategoricalPullback β γ :=
  forward F.symm γ (reverseIso F α)

/-- The reverse comparison on objects uses the actual counit. -/
theorem reverse_hom (x : I') :
    (reverseIso F α).hom.app x =
      α.inv.app (F.inverse.obj x) ≫ β'.map (F.counitIso.hom.app x) := by
  simp [reverseIso]

end SHIGURE.Ariadne.Replace
