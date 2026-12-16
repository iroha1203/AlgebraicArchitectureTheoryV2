import Formal.SHIGURE.Part4.Ariadne.BinaryData
import Formal.SHIGURE.Part4.Ariadne.PatchMaps

/-! # Full faithfulness of the restriction functor in Theorem 11.6

For two global repairs, the pullback square on morphisms gives equality
at shared vertices. The closed cover then lets us glue the two local
reidentifications and detect equality of global ones.
-/

noncomputable section
namespace SHIGURE.Ariadne.Binary
open CategoryTheory Quiver Limits
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {U W : Closed K} {H : Frame K R} {L : Layout K}

/-- Theorem 11.6 API for `parts`. The canonical overlap comparisons have
unit components, so the pullback square gives agreement even before
assuming that the two closed pieces cover the diagram. -/
private theorem parts_hom_app {A B : Repair H L Set.univ} (f : parts A U W ⟶ parts B U W)
    (x : (U.inter W).vertices) :
    f.fst.app ⟨x.val, x.property.1⟩ = f.snd.app ⟨x.val, x.property.2⟩ := by
  have h := congrFun (congrArg LocalReident.app f.w) x
  rw [LocalReident.comp_app, LocalReident.comp_app, parts_app, parts_app, one_mul, mul_one] at h
  exact h

/-- Theorem 11.6, fullness of `split`. With all candidates allowed,
glue a pullback morphism using the two pieces of the closed cover. -/
theorem split_full (H : Frame K R) (L : Layout K) (U W : Closed K)
    (c : Closed.Covers (Mayer.pieces U W)) : (Binary.split H L U W).Full where
  map_surjective {A B} f := by
    change parts A U W ⟶ parts B U W at f
    let g : ∀ b, LocalRepair.ofGlobal A (Mayer.pieces U W b) ⟶
        LocalRepair.ofGlobal B (Mayer.pieces U W b)
      | false => f.snd
      | true => f.fst
    have hg : ∀ a b (x : ((Mayer.pieces U W a).inter (Mayer.pieces U W b)).vertices),
        (g a).app ⟨x.val, x.property.1⟩ = (g b).app ⟨x.val, x.property.2⟩ := by
      intro a b x
      cases a <;> cases b
      · rfl
      · exact (parts_hom_app f ⟨x.val, x.property.2, x.property.1⟩).symm
      · exact parts_hom_app f x
      · rfl
    obtain ⟨d, hd, _⟩ := Patch.existsUnique_projectHom (Mayer.pieces U W) c
      g hg
    refine ⟨d, ?_⟩
    apply CategoricalPullback.hom_ext
    · exact hd true
    · exact hd false

/-- Theorem 11.6, faithfulness of `split`. Every vertex lies in one of
the two closed pieces, so the projections determine each component. -/
theorem split_faithful (H : Frame K R) (L : Layout K) (U W : Closed K)
    (c : Closed.Covers (Mayer.pieces U W)) : (Binary.split H L U W).Faithful where
  map_injective {A B} _ _ h := by
    apply Patch.hom_ext_of_project (Mayer.pieces U W) c
    intro b
    cases b
    · exact congrArg (fun f : parts A U W ⟶ parts B U W => f.snd) h
    · exact congrArg (fun f : parts A U W ⟶ parts B U W => f.fst) h

end SHIGURE.Ariadne.Binary
