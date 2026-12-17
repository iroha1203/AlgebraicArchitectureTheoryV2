import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepEvaluation

/-! # Canonical readings, inverse operations and uniqueness in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
variable {m : ℕ}

/-- Evaluation at zero of the identity permutation. -/
theorem atZero_one : atZero (1 : rotations m) = 0 := rfl

/-- Inverting a rotation negates its displacement. -/
theorem atZero_inv (p : rotations m) : atZero p⁻¹ = -atZero p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← atZero_mul, inv_mul_cancel, atZero_one]

/-- Commutativity follows on the actual permutations by reading their displacements. -/
theorem commute (p q : rotations m) : p * q = q * p :=
  atZero_injective (by rw [atZero_mul,atZero_mul,add_comm])

variable [NeZero m]

/-- Read the actual operation as the unique representative below the period. -/
def read (p : rotations m) : Fin m := ⟨(atZero p).val, (atZero p).val_lt⟩

/-- Reading a permutation and iterating the primitive operation recovers it. -/
theorem reconstruct (p : rotations m) : step m ^ (read p).val = p.val :=
  congrArg Subtype.val (atZero_injective (atZero_turn (atZero p)))

/-- The indicated exponent is the only possible one in the specified range. -/
theorem read_iff (p : rotations m) (j : Fin m) :
    step m ^ j.val = p.val ↔ j = read p :=
  ⟨fun e => distinct m (e.trans (reconstruct p).symm),fun e => e.symm ▸ reconstruct p⟩

/-- Integer readings cast back to their actual displacements. -/
theorem read_cast (p : rotations m) : ((read p).val : ZMod m) = atZero p :=
  ZMod.natCast_zmod_val _

/-- The actual product realizes the sum of displacements. -/
theorem turn_add (x y : ZMod m) : turn (x + y) = turn x * turn y :=
  atZero_injective (by rw [atZero_mul,atZero_turn,atZero_turn,atZero_turn])

end SHIGURE.Rotation
