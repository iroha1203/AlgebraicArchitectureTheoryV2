import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepPeriod

/-! # Composition of actual cyclic operations and evaluation at zero -/

noncomputable section
namespace SHIGURE.Rotation
variable {m : ℕ}

/-- The integer reading of a rotation is extracted solely from its action at zero. -/
def atZero (p : rotations m) : ZMod m := p.val 0

/-- The value at zero determines the action at every point. -/
theorem apply_eq (p : rotations m) (x : ZMod m) : p.val x = atZero p + x := by
  obtain ⟨p,n,rfl⟩ := p
  change (step m ^ (n : ℤ)) x = (step m ^ n) 0 + x
  rw [integer_power,shift_apply,shift_apply,add_zero]

/-- Evaluation detects equality of actual permutations. -/
theorem atZero_injective : Function.Injective (atZero (m := m)) := by
  intro p q h
  exact Subtype.ext (Equiv.ext fun x => by rw [apply_eq,apply_eq,h])

/-- Composition adds the two displacements. -/
theorem atZero_mul (p q : rotations m) : atZero (p * q) = atZero p + atZero q :=
  apply_eq p (atZero q)

/-- Realize a residue by an actual iterate of the one-step permutation. -/
def turn (x : ZMod m) : rotations m :=
  ⟨step m ^ x.val, ⟨(x.val : ℤ), zpow_natCast _ _⟩⟩

/-- The canonical exponent recovers the requested reading. -/
theorem atZero_turn [NeZero m] (x : ZMod m) : atZero (turn x) = x := by
  change (step m ^ x.val) 0 = x
  rw [power,add_zero,ZMod.natCast_zmod_val]

/-- Reading and reconstruction are inverse group homomorphisms. -/
def evaluate (m : ℕ) [NeZero m] : rotations m ≃* Multiplicative (ZMod m) where
  toFun p := Multiplicative.ofAdd (atZero p)
  invFun a := turn a.toAdd
  left_inv p := atZero_injective (atZero_turn (atZero p))
  right_inv a := congrArg Multiplicative.ofAdd (atZero_turn a.toAdd)
  map_mul' p q := congrArg Multiplicative.ofAdd (atZero_mul p q)

end SHIGURE.Rotation
