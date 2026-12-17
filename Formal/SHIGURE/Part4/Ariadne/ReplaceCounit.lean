import Formal.SHIGURE.Part4.Ariadne.ReplaceBackward

/-! # Undoing unrestricted replacement on the external pullback -/

noncomputable section
namespace SHIGURE.Ariadne.Replace
open CategoryTheory Limits
universe u v w t a b c d
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} (F : I ≌ I') (α : F.functor ⋙ β' ≅ β) (γ : J ⥤ B)

/-- Theorem 11.9. Pair the original counit with the identity of
the exterior. The two shared comparison isomorphisms cancel. -/
def counitAt (x : CategoricalPullback β' γ) :
    (forward F γ α).obj ((backward F α γ).obj x) ≅ x :=
  CategoricalPullback.mkIso (F.counitIso.app x.fst) (Iso.refl _) (by
    rw [matching, backward_matching]
    change β'.map (F.counitIso.hom.app x.fst) ≫ x.iso.hom =
      (α.hom.app (F.inverse.obj x.fst) ≫ (reverseIso F α).hom.app x.fst ≫ x.iso.hom) ≫
        γ.map (𝟙 x.snd)
    simp [reverse_hom])

/-- The counit of the two induced functors acts trivially outside. -/
def counit (α : F.functor ⋙ β' ≅ β) :
    backward F α γ ⋙ forward F γ α ≅ 𝟭 _ :=
  NatIso.ofComponents (counitAt F α γ) (fun f => by
    apply CategoricalPullback.hom_ext
    · exact F.counitIso.hom.naturality f.fst
    · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Every replacement pair is reached up to the displayed counit. -/
theorem essential : (forward F γ α).EssSurj where
  mem_essImage x := ⟨(backward F α γ).obj x, ⟨counitAt F α γ x⟩⟩

end SHIGURE.Ariadne.Replace
