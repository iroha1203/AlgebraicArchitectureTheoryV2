import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryCover
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryIntersection
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryQuotient

/-! # Removing a dyadic denominator in Proposition 13.7

## Implementation notes

Record the correction by an equality in the common ambient field.
Choosing a section of the quotient at the outset would hide the
effect of changing the correction on an individual rational.
-/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z


open Alternating

/-- Remove a dyadic rational so that what remains is integral at two. -/
def Represents (x : away 6) (z : ℤ_[2]) :=
  ∃ b : away 2, (z : ℚ_[2]) = (x.val : ℚ_[2]) - (b.val : ℚ_[2])

/-- The difference decomposition supplies a correction with denominator
a power of two, leaving a rational with denominator a power of three. -/
theorem represents (x : away 6) : ∃ z : ℤ_[2], Represents x z := by
  obtain ⟨u,v,rfl⟩ := split x
  obtain ⟨z,h⟩ := odd v
  refine ⟨z,-u,?_⟩
  change (z : ℚ_[2]) = ((v.val - u.val : ℚ) : ℚ_[2]) - ((-u.val : ℚ) : ℚ_[2])
  rw [Rat.cast_sub,Rat.cast_neg,sub_neg_eq_add,sub_add_cancel,h]

/-- Changing the correction only changes the result by an integer. -/
theorem unique {x : away 6} {z w : ℤ_[2]} (h : Represents x z) (k : Represents x w) :
    Binary.project z = Binary.project w := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := k
  rw [← sub_eq_zero,← map_sub,Binary.project_zero]
  apply intersection (c-b)
  change (↑(z-w) : ℚ_[2]) = ((c.val - b.val : ℚ) : ℚ_[2])
  rw [PadicInt.coe_sub,hb,hc,Rat.cast_sub]
  abel

/-- The residue computed with one correction. -/
def residue (x : away 6) : Classes := Binary.project (represents x).choose

/-- The residue computed with any correction. -/
theorem residue_eq {x : away 6} {z : ℤ_[2]} (h : Represents x z) :
    residue x = Binary.project z :=
  unique (represents x).choose_spec h

end SHIGURE.Binary
