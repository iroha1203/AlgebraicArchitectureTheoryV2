import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceIndependent
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceOrder

/-! # Denominators distinguish the local kernels and the overlap classes -/

noncomputable section
namespace SHIGURE.Alternating.Test

/-- The initial value one extends to a homogeneous solution over D(2). -/
theorem one_exists : ∃ g : Group (away 2), g.val 0 = 1 :=
  ⟨dyadic.symm 1,dyadic.apply_symm_apply 1⟩

/-- The same initial value cannot extend over D(3). -/
theorem one_fails : ¬ ∃ g : Group (away 3), g.val 0 = 1 := by
  rintro ⟨g,h⟩
  rw [three_zero g] at h
  exact zero_ne_one (α := away 3) h

/-- A nonzero integer gives a zero class. -/
theorem integer_cancels : project (-1) = 0 :=
  (project_zero _).mpr ⟨-1,by rw [map_neg,map_one]⟩

/-- The opposite sign gives a genuinely different class. -/
theorem sign_matters : -marked ≠ marked := by
  intro h
  have z : marked + marked = 0 := by exact (congrArg (· + marked) h.symm).trans (neg_add_cancel _)
  have e := killed
  rw [show 3 = 2 + 1 from rfl,add_smul,two_smul,z,zero_add,one_smul] at e
  exact nonzero e

end SHIGURE.Alternating.Test
