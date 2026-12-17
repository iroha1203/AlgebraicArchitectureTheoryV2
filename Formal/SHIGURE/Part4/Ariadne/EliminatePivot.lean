import Formal.SHIGURE.Part4.Ariadne.EliminateData

/-! # One Gaussian elimination step in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Eliminate

universe o u v

variable {k : Type o} [Field k] {X : Type u} {Y : Type v}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (D : X →ₗ[k] Y) (T : Y →ₗ[k] X) (a : Y →ₗ[k] k) (x : X)

/-- Theorem 11.7, step 5. In Gaussian elimination over the given field,
`h` is the nonzero entry test used by `pick`. Normalizing this column
solves the new row for every right hand side. -/
theorem pivot_solves (h : a (D (residual D T x)) ≠ 0) (y : Y) :
    a (D (pivot D T a x y)) = a y := by
  simp only [pivot, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul,
    smul_eq_mul, inv_mul_cancel₀ h, mul_one, errorRow, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [add_comm, sub_add_cancel]

/-- Theorem 11.7, step 5. The induction hypothesis `h` for a processed
row `b` gives agreement on the image of `D`. Thus the residual column
vanishes in that row and the pivot preserves its value for every input. -/
theorem pivot_preserves (b : Y →ₗ[k] k) (h : ∀ z, b (D (T (D z))) = b (D z)) (y : Y) :
    b (D (pivot D T a x y)) = b (D (T y)) := by
  have hx : b (D (residual D T x)) = 0 := by
    simp only [residual, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      map_sub, h, sub_self]
  simp only [pivot, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul,
    hx, smul_zero, add_zero]

end SHIGURE.Ariadne.Eliminate
