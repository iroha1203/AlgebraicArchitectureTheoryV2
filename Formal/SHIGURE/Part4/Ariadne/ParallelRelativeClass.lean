import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeDiagonal
import Formal.SHIGURE.Part4.Ariadne.ParallelRepairGlobal

/-! # The specified relative class in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower Quiver

open Piece
variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R
local notation "C" => fixed.relative (diagram v)

/-- The two projections through the same kernel identify native H² with the field. -/
def relativeLine : (C).homology 2 ≃+ F :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (projectTwo v) (projectTwo_onto v)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (show (projectTwo v).ker = (difference v).ker from
      SetLike.ext (same_kernel v))).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (difference v)
        (fun t => ⟨firstOnly v t,difference_first v t⟩)))

/-- This equivalence reads the signed difference of the two face entries. -/
theorem relative_read (a : fixed.rel2 D) :
    relativeLine v (projectTwo v a) = entry v false a - entry v true a := by
  let q := QuotientAddGroup.quotientKerEquivOfSurjective (projectTwo v) (projectTwo_onto v)
  have h : q.symm (projectTwo v a) = QuotientAddGroup.mk a := q.symm_apply_apply (QuotientAddGroup.mk a)
  unfold relativeLine
  rw [AddEquiv.trans_apply, show _ = _ from h]
  rfl

/-- Use the defect in the very complex targeted by the connecting homomorphism. -/
theorem relative_obstruction :
    relativeLine v (Connect.defectClass fixed (diagram v) (law v) (coherent v)) =
      v true - v false := by
  change relativeLine v (projectTwo v (fixed.defect (diagram v) (law v))) = _
  rw [relative_read]
  change label R R Vertex.t ((diagram v).delta false) -
    label R R Vertex.t ((diagram v).delta true) = _
  rw [defect_read,defect_read]
  abel

/-- Vanishing of the specified class is equivalent to an actual global repair. -/
theorem obstruction_zero :
    Connect.defectClass fixed (diagram v) (law v) (coherent v) = 0 ↔ Nonempty (Repairs v) := by
  rw [← (relativeLine v).injective.eq_iff, relative_obstruction, map_zero,
    sub_eq_zero, solvable, eq_comm]

end SHIGURE.Ariadne.ParallelEdges
