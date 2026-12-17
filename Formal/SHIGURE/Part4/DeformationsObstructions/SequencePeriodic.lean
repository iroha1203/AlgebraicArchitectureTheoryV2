import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceUnits
import Mathlib.Tactic.Ring

/-! # The alternating solution on the second principal open of Example 12.8 -/

noncomputable section
namespace SHIGURE.Alternating
open CategoryTheory SemanticChanges.AffineProtocol
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]


/-- The two entries on D(3) are −1/3 and −2/3. -/
def periodic (n : ℕ) : away 3 :=
  if n % 2 = 0 then -reciprocal 3 else -(2 * reciprocal 3)

/-- Check the same recurrence in both parities. -/
theorem periodic_diff : diff (away 3) periodic = input (away 3) := by
  funext n
  rw [diff_apply]
  by_cases h : n % 2 = 0
  · simp only [input,periodic,if_pos h,if_neg (show (n+1) % 2 ≠ 0 by omega)]
    exact Eq.trans (by ring) three_unit
  · simp only [input,periodic,if_neg h,if_pos (show (n+1) % 2 = 0 by omega)]
    ring

/-- The solution on D(3) uses the same prescribed input as on D(2). -/
def second : Lifts (away 3) := ⟨periodic,(solution _).mpr periodic_diff⟩

/-- Read the initial value in the localization. -/
theorem second_zero : second.val 0 = -reciprocal 3 := rfl

end SHIGURE.Alternating
