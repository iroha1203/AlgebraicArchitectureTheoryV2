import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceUnits

/-! # Forward recursion on the first principal open of Example 12.8 -/

noncomputable section
namespace SHIGURE.Alternating
open CategoryTheory SemanticChanges.AffineProtocol
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]


/-- Start at zero and divide by two at every stage in the first localization. -/
def forward : ℕ → away 2
  | 0 => 0
  | n+1 => reciprocal 2 * (forward n - input (away 2) n)

/-- Recursion gives all the equations of the original protocol. -/
theorem forward_diff : diff (away 2) forward = input (away 2) := by
  funext n
  rw [diff_apply,show forward (n+1) = reciprocal 2 * (forward n - input (away 2) n) from rfl,
    ← mul_assoc,two_unit,one_mul,sub_sub_cancel]

/-- The full solution over D(2), including the initial condition. -/
def first : Lifts (away 2) := ⟨forward,(solution _).mpr forward_diff⟩

/-- Its initial value supplies the base point for the Čech calculation. -/
theorem first_zero : first.val 0 = 0 := rfl

end SHIGURE.Alternating
