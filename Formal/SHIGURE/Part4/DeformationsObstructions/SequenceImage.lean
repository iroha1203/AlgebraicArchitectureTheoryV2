import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCochain
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceThree

/-! # Only dyadic corrections occur on the overlap in (13.5) -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- The contribution of the second member is always zero. -/
theorem later_zero (b : Cochains coeff 0) : component coeff edge 0 b = 0 := by
  let e := code_second (face edge 0) (by decide)
  have z := three_zero (linear (cut e.dvd) (b (face edge 0)))
  have h := congrArg (linear (cut e.symm.dvd)) z
  rw [map_zero] at h
  have hb : b (face edge 0) = 0 := h
  change linear (cut (code_dvd (face_le U edge 0))) (b (face edge 0)) = 0
  rw [hb,map_zero]

/-- An exact cochain reads as the negative of the initial value on D(2). -/
theorem dyadic_value (b : Cochains coeff 0) :
    ∃ x : away 2, fromTwo x = readEdge (delta coeff 0 b) := by
  let e := code_first (face edge 1) rfl
  refine ⟨-dyadic (linear (cut e.dvd) (b (face edge 1))),?_⟩
  rw [read_apply,delta_zero,later_zero,zero_sub,map_neg]
  rfl

end SHIGURE.Alternating
