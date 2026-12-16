import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkHypersurface
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderAxes

/-! # Smooth and singular points of the union of the axes (§12.3) -/

noncomputable section
namespace SHIGURE.FirstOrder.Axes
open MvPolynomial RationalPoint
variable (k : Type*) [Field k]

/-- At (1,0) the row contributes exactly one dimension. -/
theorem rank_one : (jacobian ![1, 0] (law k)).rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  change Module.finrank k (Submodule.span k (Set.range (fun _ : Unit =>
    row ![1, 0] (law k ())))) = 1
  rw [Set.range_const, jacobian_row]
  apply finrank_span_singleton
  intro h
  simpa using congrFun h 1

/-- At (0,0) the product has zero first variation. -/
theorem rank_zero : (jacobian ![0, 0] (law k)).rank = 0 := by
  have h : jacobian ![0, 0] (law k) = 0 := by
    ext i j
    change row ![0, 0] (law k ()) j = 0
    rw [jacobian_row]
    fin_cases j <;> rfl
  rw [h, Matrix.rank_zero]

/-- The same equation cuts a hypersurface at both points. -/
theorem criterion (a : k) :
    Algebra.FormallySmooth k (Chart ![a, 0] (equations k)) ↔
      (jacobian ![a, 0] (law k)).rank = 1 := by
  have he : equations k = Ideal.span {law k ()} := by
    unfold equations law
    rw [Set.range_const]
  rw [he]
  exact hypersurface_smooth _ (law k ()) ((on_axis k a)
    (Ideal.subset_span (Set.mem_range_self ()))) (mul_ne_zero (X_ne_zero _) (X_ne_zero _))

/-- The union of the axes is smooth at (1,0) and singular at the origin. -/
theorem contrast :
    Algebra.FormallySmooth k (Chart ![1, 0] (equations k)) ∧
    ¬ Algebra.FormallySmooth k (Chart ![0, 0] (equations k)) := by
  rw [criterion, criterion, rank_zero, rank_one]
  simp

end SHIGURE.FirstOrder.Axes
