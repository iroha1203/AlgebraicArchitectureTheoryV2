import Formal.SHIGURE.Part4.Ariadne.ReplaceBackward

/-! # The unit on glued objects in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Replace
open CategoryTheory Limits
universe u v w t a b c d
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} (F : I ≌ I') (α : F.functor ⋙ β' ≅ β) (γ : J ⥤ B)

/-- The original unit and the reverse comparison cancel on the
shared groupoid by naturality and the triangle identity. -/
theorem unit_shared (x : I) :
    β.map (F.unitIso.hom.app x) ≫ (reverseIso F α).hom.app (F.functor.obj x) ≫
      α.hom.app x = 𝟙 _ := by
  have h := α.inv.naturality (F.unitIso.hom.app x)
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map] at h
  rw [reverse_hom, Category.assoc, reassoc_of% h,
    ← Category.assoc (β'.map _), ← β'.map_comp, F.functor_unitIso_comp]
  simp

/-- Theorem 11.9. Pair the internal unit with the external identity. -/
def unitAt (x : CategoricalPullback β γ) :
    x ≅ (backward F α γ).obj ((forward F γ α).obj x) :=
  CategoricalPullback.mkIso (F.unitIso.app x.fst) (Iso.refl _) (by
    have h := congrArg (fun g => g ≫ x.iso.hom) (unit_shared F α x.fst)
    rw [backward_matching, matching]
    simpa [internal, external] using h)

/-- The induced unit is natural on pairs of compatible arrows. -/
def unit (α : F.functor ⋙ β' ≅ β) :
    𝟭 _ ≅ forward F γ α ⋙ backward F α γ :=
  NatIso.ofComponents (unitAt F α γ) (fun f => by
    apply CategoricalPullback.hom_ext
    · exact F.unitIso.hom.naturality f.fst
    · exact (Category.comp_id _).trans (Category.id_comp _).symm)

end SHIGURE.Ariadne.Replace
