import Formal.SHIGURE.Part4.Ariadne.ReplaceData

/-! # Full faithfulness of unrestricted replacement in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Replace
open CategoryTheory Limits
universe u v w t a b c d
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} (F : I ≌ I') (α : F.functor ⋙ β' ≅ β) (γ : J ⥤ B)

/-- Theorem 11.9. Lift the internal arrow and keep the external arrow.
Naturality of the shared comparison recovers the original gluing square. -/
theorem full : (forward F γ α).Full where
  map_surjective {x y} f := by
    let g := F.functor.preimage (X := x.fst) (Y := y.fst) f.fst
    have hg : F.functor.map g = f.fst :=
      F.functor.map_preimage (X := x.fst) (Y := y.fst) f.fst
    have comm : β.map g ≫ y.iso.hom = x.iso.hom ≫ γ.map f.snd := by
      have h := f.w
      rw [matching, matching, Iso.trans_hom, Iso.trans_hom, Category.assoc] at h
      apply (cancel_epi (α.hom.app x.fst)).mp
      rw [← α.hom.naturality_assoc g, Functor.comp_map, hg]
      exact h
    exact ⟨⟨g, f.snd, comm⟩, CategoricalPullback.hom_ext hg rfl⟩

/-- Theorem 11.9. Faithfulness on the internal component and the unchanged
external component detect equality of pullback arrows. -/
theorem faithful : (forward F γ α).Faithful where
  map_injective {x y} _ _ h := by
    apply CategoricalPullback.hom_ext
    · apply F.functor.map_injective
      exact congrArg (fun p : (forward F γ α).obj x ⟶ (forward F γ α).obj y => p.fst) h
    · exact congrArg (fun p : (forward F γ α).obj x ⟶ (forward F γ α).obj y => p.snd) h

end SHIGURE.Ariadne.Replace
