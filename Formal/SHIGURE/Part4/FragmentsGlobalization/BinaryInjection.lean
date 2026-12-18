import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryResidue

/-! # The Čech quotient embeds in the 2-adic quotient -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z


open Alternating

/-- The map after removing both choices of representative. -/
def inclusion : Alternating.Quot →+ Classes :=
  QuotientAddGroup.lift changes reduce (fun x hx => (reduce_zero x).mpr hx)

/-- The formula is valid for every overlap representative and every correction. -/
theorem inclusion_apply {x : away 6} {z : ℤ_[2]} (h : Represents x z) :
    inclusion (Alternating.project x) = Binary.project z :=
  residue_eq h

/-- No nonzero Čech class becomes zero. -/
theorem injective : Function.Injective inclusion := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q h
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective changes q
  exact (QuotientAddGroup.eq_zero_iff x).mpr ((reduce_zero x).mp h)

end SHIGURE.Binary
