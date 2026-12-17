import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformDifference
import Mathlib.Algebra.AddTorsor.Defs

/-! # Actual equation lifts acted on by the generated ring in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable [NeZero m] (G : Graph V E) (c : E → ZMod m)
  (U : I → Set (V ⊕ E)) (X : (Region U)ᵒᵖ)

/-- Shift each vertex by its component of the same generated residue.
Uniformity preserves every edge equation. -/
def translate (q : (equations m U).Ring X) (x : G.Lift c X.unop.val) : G.Lift c X.unop.val := by
  let f := residues m U X q
  refine ⟨fun v => f.val v + x.val v,fun e he hs ht => ?_⟩
  dsimp only
  rw [f.property ⟨G.dst e,ht⟩ ⟨G.src e,hs⟩,add_sub_add_left_eq_sub,x.property e he hs ht]

/-- The shift uses the generated quotient on both empty and nonempty regions. -/
theorem translate_apply (q : (equations m U).Ring X) (x : G.Lift c X.unop.val) (v : Point X.unop.val) :
    (G.translate c U X q x).val v = (residues m U X q).val v + x.val v := rfl

/-- The action on the equation side of Theorem 12.6. -/
def shifts : AddAction ((equations m U).Ring X) (G.Lift c X.unop.val) where
  vadd := G.translate c U X
  zero_vadd x := by
    apply Subtype.ext
    funext v
    change (G.translate c U X 0 x).val v = x.val v
    rw [translate_apply,map_zero]
    exact zero_add _
  add_vadd p q x := by
    apply Subtype.ext
    funext v
    change (G.translate c U X (p+q) x).val v =
      (G.translate c U X p (G.translate c U X q x)).val v
    rw [translate_apply,translate_apply,translate_apply,map_add]
    exact add_assoc _ _ _

end Graph
end SHIGURE.Rotation
