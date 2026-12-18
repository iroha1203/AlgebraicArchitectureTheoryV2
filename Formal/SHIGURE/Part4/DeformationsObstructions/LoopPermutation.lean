import Formal.SHIGURE.Part4.DeformationsObstructions.LoopFour
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopVertex
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-! # Testing the order of multiplication in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory
namespace Test

/-- A single object with nonabelian automorphism group S₃. -/
abbrev base := SingleObj.star (Equiv.Perm (Fin 3))

/-- The transposition of 0 and 1. -/
def first : base ⟶ base := (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3))

/-- The transposition of 1 and 2. -/
def second : base ⟶ base := (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3))

/-- The two composites disagree already on the label 0. -/
theorem different : first ≫ second ≠ second ≫ first := by
  intro h
  have e := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
  exact (by decide : (2 : Fin 3) ≠ 1) e

/-- Exactly the prescribed order gives a commuting triangle. -/
theorem order :
    defect first second (second ≫ first) = 1 ∧
    defect second first (second ≫ first) ≠ 1 :=
  ⟨(defect_one ..).mpr rfl,fun h => different ((defect_one ..).mp h)⟩

/-- The change of base vertex can move the loop itself. -/
theorem moves : transport first (asIso second) ≠ asIso second := by
  intro h
  have e : inv first ≫ second ≫ first = second := congrArg Iso.hom h
  apply different
  simpa only [IsIso.hom_inv_id_assoc] using congrArg (first ≫ ·) e.symm

end Test

end SHIGURE.Banded.Loop
