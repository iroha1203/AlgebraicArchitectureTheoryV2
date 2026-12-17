import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCover
import Mathlib.Algebra.Field.ZMod

/-! # The two closed points distinguish the ordered members -/

noncomputable section
namespace SHIGURE.Alternating


/-- The actual prime ideal obtained by reduction modulo p. -/
def point (p : ℕ) [Fact p.Prime] : PrimeSpectrum ℤ :=
  ⟨RingHom.ker (Int.castRingHom (ZMod p)),RingHom.ker_isPrime _⟩

/-- The closed point over two belongs only to D(3). -/
theorem at_two : point 2 ∉ domain 2 ∧ point 2 ∈ domain 3 := by
  change ¬ ¬ ((2 : ℤ) : ZMod 2) = 0 ∧ ¬ ((3 : ℤ) : ZMod 2) = 0
  decide

/-- The point over three belongs only to D(2). -/
theorem at_three : point 3 ∈ domain 2 ∧ point 3 ∉ domain 3 := by
  change (¬ ((2 : ℤ) : ZMod 3) = 0) ∧ ¬ ¬ ((3 : ℤ) : ZMod 3) = 0
  decide

/-- The principal overlap contains the closed point over five. -/
theorem at_five : (letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    point 5 ∈ domain 6) := by
  change ¬ ((6 : ℤ) : ZMod 5) = 0
  decide

end SHIGURE.Alternating
