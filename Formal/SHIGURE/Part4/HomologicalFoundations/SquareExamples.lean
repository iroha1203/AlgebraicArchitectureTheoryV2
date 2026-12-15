import Formal.SHIGURE.Part4.HomologicalFoundations.SquareClass
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the obstruction in Theorem 12.2

Implementation notes. Both tests use the same square-zero extension.
The base point has a lift, whereas the identity point of the residue
field would force 2 to vanish modulo 4.
-/

noncomputable section
namespace SHIGURE.SquareZero
open Algebra

/-- The reduction modulo two as an algebra map over the integers. -/
def modTwo : ZMod 4 →ₐ[ℤ] ZMod 2 :=
  { ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) with
    commutes' := fun r => by simp }

/-- An extension with points that do and do not admit lifts. -/
def four : Extension ℤ (ZMod 2) :=
  Extension.ofSurjective modTwo (ZMod.castHom_surjective (by decide : 2 ∣ 4))

/-- The only nonzero element of the kernel is 2, and its square is zero. -/
theorem four_square : four.ker ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  change ∀ x : ZMod 4, modTwo x = 0 → ∀ y : ZMod 4, modTwo y = 0 → x * y = 0
  decide

/-- The integer point of the base lifts. -/
theorem base_lifts : Nonempty (Lift ℤ four) :=
  ⟨Algebra.ofId ℤ four.Ring, fun a => by
    exact IsScalarTower.algebraMap_apply ℤ four.Ring (ZMod 2) a |>.symm⟩

/-- The identity on the residue field cannot lift as a ring map. -/
theorem field_no_lift : IsEmpty (Lift (ZMod 2) four) := by
  constructor
  intro g
  let f : ZMod 2 →ₐ[ℤ] ZMod 4 := g.val
  have h := congrArg f (show (2 : ZMod 2) = 0 by decide)
  rw [map_ofNat, map_zero] at h
  exact (by decide : (2 : ZMod 4) ≠ 0) h

/-- The class over the integer base vanishes in every polynomial presentation. -/
theorem base_class_zero {ι : Type} (S : Generators ℤ ℤ ι) :
    specified S four = 0 :=
  (specified_zero_iff S four_square).mpr base_lifts

/-- The residue field point has a nonzero class in every polynomial presentation. -/
theorem field_class_ne {ι : Type} (S : Generators ℤ (ZMod 2) ι) :
    specified S four ≠ 0 := by
  rw [Ne, specified_zero_iff S four_square]
  exact fun ⟨g⟩ => field_no_lift.false g

/-- Both outcomes occur using the canonical free presentations. -/
theorem contrasting_classes :
    specified (Generators.self ℤ ℤ) four = 0 ∧
    specified (Generators.self ℤ (ZMod 2)) four ≠ 0 :=
  ⟨base_class_zero _, field_class_ne _⟩

end SHIGURE.SquareZero
