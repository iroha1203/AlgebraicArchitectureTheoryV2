import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionGlue

/-! # A coupling constraint in degree zero of Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open Ariadne.Piece

namespace Test

/-- Keep more vertices, with the second one fixed as soon as it appears. -/
def interval (n : ℕ) := Set.Iic n

/-- Intervals are nested. -/
theorem nested : Monotone interval := fun _ _ h _ p => le_trans p h

/-- A genuine countably infinite presentation of independent integer coordinates. -/
abbrev groups (_ : ℕ) := ℤ

/-- A cochain on the first vertex taking the value one. -/
def first : Relative groups {1} (interval 0) :=
  ⟨fun _ => 1,(mem_relative _ _ _).mpr fun i h =>
    False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.le_of_eq (Set.mem_singleton_iff.mp h).symm) i.property))⟩

/-- The original independent transitions are all onto. -/
theorem independent : ∀ n, Function.Surjective (step groups {1} nested n) :=
  step_onto groups {1} nested

/-- But requiring equal values at the two vertices as soon as both
appear prevents extending the first cochain. -/
theorem coupled :
    ¬ ∃ x : Relative groups {1} (interval 1),
      x.val ⟨0,Nat.zero_le 1⟩ = x.val ⟨1,Nat.le_refl 1⟩ ∧
        step groups {1} nested 0 x = first := by
  rintro ⟨x,e,h⟩
  have z : x.val ⟨1,Nat.le_refl 1⟩ = 0 :=
    (mem_relative groups {1} _).mp x.property _ rfl
  have o : x.val ⟨0,Nat.zero_le 1⟩ = 1 :=
    congrFun (congrArg Subtype.val h) ⟨0,Nat.le_refl 0⟩
  exact one_ne_zero (o.symm.trans (e.trans z))

/-- The ordinary countably infinite system still recovers all
integer cochains vanishing at the fixed vertex. -/
theorem recovered : Function.Bijective (family groups {1} nested) :=
  bijective groups {1} nested fun i => ⟨i,Nat.le_refl i⟩

end Test

end SHIGURE.Exhaustion
