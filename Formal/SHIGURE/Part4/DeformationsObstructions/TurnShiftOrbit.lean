import Formal.SHIGURE.Part4.DeformationsObstructions.TurnShiftData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateRestriction

/-! # Free transitivity on the actual equation lifts -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable [NeZero m] (G : Graph V E) (c : E → ZMod m)
  (U : I → Set (V ⊕ E)) (X : (Region U)ᵒᵖ)

/-- The original restriction preserves the translation by the generated class. -/
theorem cut_translate {Y : (Region U)ᵒᵖ} (f : X ⟶ Y)
    (q : (equations m U).Ring X) (x : G.Lift c X.unop.val) :
    G.cutLift c (leOfHom f.unop) (G.translate c U X q x) =
      G.translate c U Y ((equations m U).cut f q) (G.cutLift c (leOfHom f.unop) x) := by
  apply Subtype.ext
  funext v
  rw [translate_apply,residues_cut]
  rfl

/-- Equality on all vertices detects the displacement, including on an empty region. -/
theorem free (x : G.Lift c X.unop.val) : Function.Injective fun q => G.translate c U X q x := by
  intro p q e
  apply (residues m U X).injective
  apply Subtype.ext
  funext v
  have h := congrArg (fun y : G.Lift c X.unop.val => y.val v) e
  exact add_right_cancel (b := x.val v) h

/-- The unique displacement is constructed by taking the uniform difference
back through the isomorphism obtained from the principal ideal. -/
theorem orbit (H : G.Cover U) (x : G.Lift c X.unop.val) :
    Function.Bijective fun q => G.translate c U X q x := by
  refine ⟨G.free c U X x,fun y => ?_⟩
  let d : scalars (ZMod m) X.unop.val :=
    ⟨_,uniform_difference (H.region _) (H.all_connected _) x y⟩
  refine ⟨(residues m U X).symm d,Subtype.ext (funext fun v => ?_)⟩
  rw [translate_apply,RingEquiv.apply_symm_apply]
  exact sub_add_cancel _ _

end Graph
end SHIGURE.Rotation
