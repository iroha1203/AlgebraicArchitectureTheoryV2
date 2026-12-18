import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLower
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiScalar
import Mathlib.Data.ZMod.Basic

/-! # A pair correction survives in the triple quotient of Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w


namespace Test

/-- The pair correction is killed in the first-order pair quotient. -/
theorem pair_vanishes :
    (pairTop (ZMod 2)).project (two (ZMod 2) 0 * two (ZMod 2) 1) = 0 := by
  rw [two_product,← RingHom.mem_ker,TopLine.kernel,TopLine.mem]
  exact ⟨1,rfl⟩

/-- In Q₂ the same two directions still have nonzero product. -/
theorem pair_survives :
    (tripleTop (ZMod 2)).project (three (ZMod 2) 0 * three (ZMod 2) 1) ≠ 0 := by
  rw [← map_zero (tripleTop (ZMod 2)).project]
  change (tripleTop (ZMod 2)).project (pack₃ 0 1 0 0 0 0 0 0 * pack₃ 0 0 1 0 0 0 0 0) ≠
    (tripleTop (ZMod 2)).project (pack₃ 0 0 0 0 0 0 0 0)
  rw [pack₃_mul,ne_eq,lower_triple]
  decide

/-- But the nonzero triple product has zero image. -/
theorem triple_vanishes :
    (tripleTop (ZMod 2)).project (three (ZMod 2) 0 * three (ZMod 2) 1 * three (ZMod 2) 2) = 0 := by
  rw [three_product,← RingHom.mem_ker,TopLine.kernel,TopLine.mem]
  exact ⟨1,rfl⟩

end Test

end SHIGURE.Mixed
