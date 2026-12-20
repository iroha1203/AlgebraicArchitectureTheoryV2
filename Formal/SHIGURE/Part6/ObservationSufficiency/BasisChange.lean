import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Invariant and coordinate-dependent readings in §20.1

## Implementation notes

Using two possibly different finite index types lets us compare bases
without choosing a bijection of their indices. In a marked chart the
change-of-basis matrices still determine every individual new entry.
-/

namespace SHIGURE.Query

variable {R : Type*} [CommRing R] {I J : Type*} [Fintype I] [Fintype J]

/-- The trace reading is invariant under any invertible basis change. -/
theorem trace_conjugate [DecidableEq I] (g : (Matrix I I R)ˣ) (M : Matrix I I R) :
    Matrix.trace ((g : Matrix I I R) * M * (↑g⁻¹ : Matrix I I R)) = Matrix.trace M :=
  Matrix.trace_units_conj g M

omit [Fintype J] in
/-- The transformation law for a reading at one marked matrix entry. -/
theorem conjugate_entry (g : Matrix J I R) (M : Matrix I I R) (h : Matrix I J R)
    (a b : J) :
    (g * M * h) a b = ∑ j, (∑ i, g a i * M i j) * h j b := by
  simp only [Matrix.mul_apply]

variable {X : Type*} [AddCommGroup X] [Module R X] [DecidableEq I] [DecidableEq J]

/-- The actual matrices in two bases obey the stated transformation law. -/
theorem matrix_change (a : Module.Basis I R X) (b : Module.Basis J R X) (f : X →ₗ[R] X) :
    LinearMap.toMatrix b b f =
      LinearMap.toMatrix a b LinearMap.id * LinearMap.toMatrix a a f *
        LinearMap.toMatrix b a LinearMap.id := by
  rw [← LinearMap.toMatrix_comp a a b, ← LinearMap.toMatrix_comp b a b]
  rfl

/-- For an endomorphism of a finite free module, the trace computed in
either basis agrees, including the rank-zero case. -/
theorem trace_basis (a : Module.Basis I R X) (b : Module.Basis J R X) (f : X →ₗ[R] X) :
    Matrix.trace (LinearMap.toMatrix b b f) = Matrix.trace (LinearMap.toMatrix a a f) := by
  rw [matrix_change a b f, Matrix.trace_mul_cycle, ← LinearMap.toMatrix_comp a b a,
    LinearMap.id_comp, LinearMap.toMatrix_id, Matrix.one_mul]

end SHIGURE.Query
