import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDyadic
import Formal.SHIGURE.Part4.DeformationsObstructions.SequencePeriodic
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceAction

/-! # The actual difference on D(6) in Example 12.8 -/

noncomputable section
namespace SHIGURE.Alternating
open CategoryTheory SemanticChanges.AffineProtocol
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]


/-- The two arrows of Example 7.11 are defined on the full protocol. -/
def firstArrow : fixedModel (away 2) (fun _ => 0) ⟶ fixedModel (away 2) (input (away 2)) :=
  (arrows _).symm first

/-- The arrow determined by the period-two sequence. -/
def secondArrow : fixedModel (away 3) (fun _ => 0) ⟶ fixedModel (away 3) (input (away 3)) :=
  (arrows _).symm second

/-- Restriction from D(2) to D(6). -/
def fromTwo : away 2 →+* away 6 := cut (by decide : (2 : ℤ) ∣ 6)

/-- Restriction from D(3) to D(6). -/
def fromThree : away 3 →+* away 6 := cut (by decide : (3 : ℤ) ∣ 6)

/-- The difference of the complete sequences in the order of (13.5). -/
def difference : Group (away 6) :=
  gap (restrict fromThree second) (restrict fromTwo first)

/-- The initial coordinate is already an equality in the localization. -/
theorem initial : difference.val 0 = -fromThree (reciprocal 3) := by
  change fromThree (second.val 0) - fromTwo (first.val 0) = _
  rw [second_zero,first_zero,map_neg,map_zero,sub_zero]

/-- The sign of the difference inside the common field. -/
theorem value : (difference.val 0).val = -1 / 3 := by
  rw [initial]
  change -(1 / ((3 : ℤ) : ℚ)) = _
  norm_num

end SHIGURE.Alternating
