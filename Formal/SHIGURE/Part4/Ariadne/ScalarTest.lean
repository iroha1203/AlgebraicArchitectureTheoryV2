import Formal.SHIGURE.Part4.Ariadne.ScalarExample
import Formal.SHIGURE.Part4.Ariadne.ScalarLocal
import Formal.SHIGURE.Part4.Ariadne.SectionsExample

/-! # Scaling the correcting edge of the loop example in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (k : Type u) [Field k]

/-- Scaling a correction supported on the second loop scales the actual
negative face defect by the same scalar. -/
theorem scaled_right (r a : k) :
    Scalar.localEdge k (scalar_linear k) boundary
        (r • (onFace (Multiplicative.ofAdd a)).val) =
      r • -boundary.delta (frame (Multiplicative.ofAdd a)) := by
  rw [map_smul, Scalar.localEdge_apply, onFace_equation]

/-- The local face differential is nonzero over every field, including
characteristic two, since it detects the correction with label one. -/
theorem scalar_face_nonzero : Scalar.localEdge k (scalar_linear k) boundary ≠ 0 := by
  intro h
  have he := scaled_right k 1 1
  rw [h, LinearMap.zero_apply, one_smul, eq_comm, neg_eq_zero] at he
  have e := congrFun he ⟨(), trivial⟩
  change (frame (Multiplicative.ofAdd (1 : k))).delta () = 0 at e
  exact (one_ne_zero : (1 : k) ≠ 0) ((delta_iff (Multiplicative.ofAdd (1 : k)) ()).mp e)

end SHIGURE.Ariadne.ReferenceExample
