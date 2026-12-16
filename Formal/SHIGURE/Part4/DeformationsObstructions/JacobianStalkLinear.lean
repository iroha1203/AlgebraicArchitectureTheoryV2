import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderLocal

/-!
# Polynomial representatives of cotangent vectors in Theorem 12.4

Use the shifted coordinates at the specified point. The representative is
chosen in the polynomial ring so that clearing denominators can be done
after comparing the linear parts.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial RationalPoint
variable {k ι : Type*} [Field k] [Fintype ι] (x : ι → k)

/-- Represent a row by the corresponding linear combination of the shifted coordinates. -/
def linearPart : (ι → k) →ₗ[k] MvPolynomial ι k where
  toFun v := ∑ i, C (v i) * (X i - C (x i))
  map_add' u v := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
      RingHom.id_apply, Algebra.smul_def, algebraMap_eq]

/-- Linear representatives vanish at the center. -/
theorem linearPart_mem (v : ι → k) : linearPart x v ∈ pointIdeal x := by
  rw [RingHom.mem_ker]
  simp [linearPart]

/-- Each standard row represents a single shifted coordinate. -/
theorem linearPart_single [DecidableEq ι] (i : ι) :
    linearPart x (Pi.single i 1) = X i - C (x i) := by
  simp [linearPart, Pi.single_apply]

/-- The row of a linear representative is exactly the original row. -/
theorem row_linearPart (v : ι → k) : row x (linearPart x v) = v := by
  classical
  funext j
  simp only [row, linearPart, LinearMap.coe_mk, AddHom.coe_mk, map_sum, pderiv_C_mul,
    map_mul, map_sub, pderiv_C, sub_zero, aeval_C, pderiv_X]
  simp [Pi.single_apply]

omit [Fintype ι] in
/-- The difference from the constant term vanishes at the point. -/
theorem centered_mem (p : MvPolynomial ι k) : p - C (aeval x p) ∈ pointIdeal x := by
  rw [RingHom.mem_ker]
  simp

/-- Modulo the square of the point ideal every polynomial is its affine linearization. -/
theorem remainder_mem (p : MvPolynomial ι k) :
    p - C (aeval x p) - linearPart x (row x p) ∈ pointIdeal x ^ 2 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [row_C]
  | add p q hp hq =>
    rw [map_add, map_add, row_add, map_add, add_sub_add_comm, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, map_mul, row_mul, row_X, aeval_X, map_add, map_smul, map_smul,
      linearPart_single, Algebra.smul_def, Algebra.smul_def, algebraMap_eq]
    have h := Ideal.mul_mem_mul (centered_mem x p) (centered_mem x (X i))
    rw [aeval_X, ← pow_two] at h
    convert Ideal.add_mem _ h (Ideal.mul_mem_left _ (C (x i)) hp) using 1
    ring

end SHIGURE.FirstOrder
