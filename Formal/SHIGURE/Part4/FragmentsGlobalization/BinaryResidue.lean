import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryAdjust
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceClass

/-! # Kernel of the residue map on the principal overlap -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z


open Alternating

/-- The residue adds because the sum of corrections is an allowed correction. -/
def reduce : away 6 →+ Classes where
  toFun := residue
  map_zero' := by
    refine (residue_eq (z := 0) ⟨0,?_⟩).trans (map_zero _)
    change ((0 : ℤ_[2]) : ℚ_[2]) = ((0 : ℚ) : ℚ_[2]) - ((0 : ℚ) : ℚ_[2])
    simp
  map_add' x y := by
    obtain ⟨z,b,hb⟩ := represents x
    obtain ⟨w,c,hc⟩ := represents y
    rw [residue_eq (x := x) (z := z) ⟨b,hb⟩,
      residue_eq (x := y) (z := w) ⟨c,hc⟩, ← map_add]
    refine residue_eq ⟨b+c,?_⟩
    change (↑(z+w) : ℚ_[2]) =
      ((x.val + y.val : ℚ) : ℚ_[2]) - ((b.val + c.val : ℚ) : ℚ_[2])
    rw [PadicInt.coe_add,hb,hc,Rat.cast_add,Rat.cast_add]
    abel

/-- The corrections account for the full kernel. -/
theorem reduce_zero (x : away 6) : reduce x = 0 ↔ x ∈ changes := by
  constructor
  · intro h
    obtain ⟨z,b,hb⟩ := represents x
    change residue x = 0 at h
    rw [residue_eq (z := z) ⟨b,hb⟩, Binary.project_zero] at h
    obtain ⟨m,rfl⟩ := h
    refine ⟨m+b,?_⟩
    apply Subtype.ext
    change (m : ℚ) + b.val = x.val
    apply Rat.cast_injective (α := ℚ_[2])
    rw [Rat.cast_add,Rat.cast_intCast,← PadicInt.coe_intCast,hb,sub_add_cancel]
  · rintro ⟨b,rfl⟩
    refine (residue_eq (z := 0) ⟨b,?_⟩).trans (map_zero _)
    change ((0 : ℤ_[2]) : ℚ_[2]) = (b.val : ℚ_[2]) - (b.val : ℚ_[2])
    simp

end SHIGURE.Binary
