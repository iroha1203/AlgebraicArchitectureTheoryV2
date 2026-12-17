import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceData
import Mathlib.Algebra.AddTorsor.Defs

/-! # The translation action in Example 12.8 and Proposition 13.7

## Implementation notes

The kernel of (13.4) acts even when the equation has no global solution.
We supply the torsor explicitly on inhabited fibers, so that using the action
does not require choosing a global origin. Computing subtraction directly on
sequences, instead of inverting a bijection by choice, keeps the sign and the
initial coordinate of the Čech difference in (13.5) visible.
-/

noncomputable section
namespace SHIGURE.Alternating
universe u
variable {R : Type u} [CommRing R]

/-- Translation by a homogeneous solution preserves the prescribed input of (13.4). -/
def shift (g : Group R) (x : Lifts R) : Lifts R := by
  refine ⟨g.val + x.val, (solution _).mpr ?_⟩
  rw [map_add, AddMonoidHom.mem_ker.mp g.property, zero_add, (solution _).mp x.property]

/-- Evaluate the action at a protocol stage, for comparison under restriction. -/
theorem shift_apply (g : Group R) (x : Lifts R) (n : ℕ) :
    (shift g x).val n = g.val n + x.val n := rfl

/-- The kernel acts by addition on every solution set in Example 12.8. -/
instance action : AddAction (Group R) (Lifts R) where
  vadd := shift
  zero_vadd x := Subtype.ext (zero_add x.val)
  add_vadd g h x := Subtype.ext (add_assoc g.val h.val x.val)

/-- Subtracting two solutions of (13.4) cancels the inhomogeneous term. -/
def gap (x y : Lifts R) : Group R := by
  refine ⟨x.val - y.val, AddMonoidHom.mem_ker.mpr ?_⟩
  rw [map_sub, (solution _).mp x.property, (solution _).mp y.property, sub_self]

/-- The order in (13.5) is the solution on the second open minus that on the first. -/
theorem gap_apply (x y : Lifts R) (n : ℕ) :
    (gap x y).val n = x.val n - y.val n := rfl

/-- The difference transports the second solution to the first. -/
theorem shift_gap (x y : Lifts R) : shift (gap x y) y = x :=
  Subtype.ext (sub_add_cancel x.val y.val)

/-- Subtraction recovers the unique translating sequence on the overlap. -/
theorem gap_shift (g : Group R) (y : Lifts R) : gap (shift g y) y = g :=
  Subtype.ext (add_sub_cancel_right g.val y.val)

/-- Simple transitivity in Proposition 13.7, based at any given local solution. -/
theorem shift_bijective (y : Lifts R) : Function.Bijective fun g => shift g y := by
  have left : Function.LeftInverse (fun x => gap x y) (fun g => shift g y) :=
    fun g => gap_shift g y
  exact ⟨left.injective, fun x => ⟨gap x y, shift_gap x y⟩⟩

/-- Local existence in Example 12.8 gives the torsor used by the Čech construction. -/
def torsor (R : Type u) [CommRing R] [h : Nonempty (Lifts R)] :
    AddTorsor (Group R) (Lifts R) where
  nonempty := h
  toAddAction := action
  vsub := gap
  vsub_vadd' := shift_gap
  vadd_vsub' := gap_shift

end SHIGURE.Alternating
