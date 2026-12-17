import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCochain

/-! # Realizing dyadic values by the Čech differential in (13.5) -/

noncomputable section
namespace SHIGURE.Alternating

open Cech

/-- For the quotient in (13.5), every value from D(2) occurs under `readEdge`
on an exact cochain. The order of the cover in Example 12.8 gives the sign
of the initial value on the first open. -/
theorem realizes (x : away 2) :
    ∃ b : Cochains coeff 0, readEdge (delta coeff 0 b) = fromTwo x := by
  let b : Cochains coeff 0 := fun s =>
    if h : s 0 = 0 then linear (cut (code_first s h).symm.dvd) (dyadic.symm (-x))
    else 0
  refine ⟨b, ?_⟩
  rw [read_apply, delta_zero]
  change cut code_edge.dvd
    ((linear (cut (code_dvd (face_le U edge 0))) (b (face edge 0)) -
      linear (cut (code_dvd (face_le U edge 1))) (b (face edge 1))).val 0) = _
  simp only [b, dif_neg (show face edge 0 0 ≠ 0 from by decide),
    dif_pos (show face edge 1 0 = 0 from rfl)]
  change 0 - fromTwo (dyadic (dyadic.symm (-x))) = fromTwo x
  rw [AddEquiv.apply_symm_apply, map_neg, zero_sub, neg_neg]

end SHIGURE.Alternating
