import Formal.SHIGURE.Part6.PartialPresentations.AffineValue
import Formal.SHIGURE.Part6.PartialPresentations.DifferenceGap
import Formal.SHIGURE.Part6.PartialPresentations.ReadOnce

/-! # Normalizing a repeated slot (Example 18.7 and Proposition 18.9)

## Implementation notes

The bit-valued slot ranges over two integers. This subset itself need not
be an affine lattice. The difference is zero even on the ambient integer
line. We compute that stronger fact by the affine test, then restrict the
identity to the actual possible slot values.
-/

namespace SHIGURE.Observation.DifferenceGap

open Matrix Smith

/-- The two occurrences of ξ contribute to the very same column. -/
def normalized : Mat ℤ 1 1 := (1 : Mat ℤ 1 1) - 1

/-- Applying that row is exactly subtracting the two readings. -/
theorem normalized_apply (x : Fin 1 → ℤ) : normalized *ᵥ x = x - x := by
  rw [normalized, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- The affirmative branch of Proposition 18.9 holds already on the whole line. -/
theorem normalized_yes :
    affineTruth integerStrategy 0 (1 : Mat ℤ 1 1) normalized 0 = .yes := by
  rw [affineTruth_yes_iff]
  simp [normalized]

/-- Classical truth of the original atom is exactly the normalized test on its slot. -/
theorem holds_normalized {w : World frame} (hw : w ∈ presentation.Comp) :
    atom.Holds w input ↔
      normalized *ᵥ (fun _ => ((w.slot () : Fin 2).val : ℤ)) = 0 := by
  rw [normalized_apply, sub_self]
  exact iff_of_true (holds hw) rfl

/-- The computed answer agrees with supervaluation and differs from the local reading. -/
theorem computed_difference :
    let t := affineTruth integerStrategy 0 (1 : Mat ℤ 1 1) normalized 0
    value presentation.Comp (fun w => atom.Holds w input) = some t ∧
      atom.eval presentation.readings input ≠ t := by
  rw [normalized_yes]
  exact ⟨difference_gap.2, by rw [difference_gap.1]; decide⟩

/-- With a single leaf and its one assigned slot the product extension condition holds.
The original term within this leaf still reads the same slot twice. -/
theorem atomic_independent :
    (QF.atom ()).Independent presentation (fun _ => {()}) := by
  intro x _
  obtain ⟨w, hw, e⟩ := realizes (x ())
  exact ⟨w, hw, fun i _ => by cases i; exact e⟩

/-- Even with just one atomic block and no logical connectives, the strong
Kleene answer need not be exact. This is the atomic premise of Theorem 18.8. -/
theorem atomic_incomplete :
    value presentation.Comp (fun w => atom.Holds w input) ≠
      some (atom.eval presentation.readings input) := by
  rw [difference_gap.2, difference_gap.1]
  decide

end SHIGURE.Observation.DifferenceGap
