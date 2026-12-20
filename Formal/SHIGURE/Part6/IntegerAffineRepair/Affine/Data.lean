import Formal.SHIGURE.Part6.RepairObservation.Linear.Kernel
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Integral affine families and their concrete replies

Setting 21.22. Equation (21.14) uses integer matrices and the translate
of an arbitrary subgroup of the integer input module.

## Implementation notes

A subgroup as input permits the mathematical characterization without
supplying an ordered generating matrix. The order isomorphism with
integer submodules lets us use the same correction equation and actual
output type as in (21.4). A particular presentation by generators can
subsequently be forgotten without changing the set of inputs.
-/

namespace SHIGURE.Correction.Integral

open Matrix

/-- The data of (21.14), including the subgroup itself. No solvability,
saturation or choice of generators is required of the family. -/
@[ext]
structure Data (n p q : ℕ) where
  /-- Allowed correction matrix. -/
  D : Matrix (Fin q) (Fin p) ℤ
  /-- Linear dependence of the right hand side on the input. -/
  B : Matrix (Fin q) (Fin n) ℤ
  /-- Right hand side at the ambient zero. -/
  b : Fin q → ℤ
  /-- The chosen origin of the input translate. -/
  v₀ : Fin n → ℤ
  /-- All directions of the translate. -/
  N : AddSubgroup (Fin n → ℤ)

namespace Data

variable {n p q : ℕ} (P : Data n p q)

/-- Equation (21.14) as a correction over the integer ring. -/
def E : Correction ℤ (Fin n → ℤ) (Fin p → ℤ) (Fin q → ℤ) :=
  ⟨P.D.mulVecLin, P.B.mulVecLin, P.b⟩

/-- The entire input family of Setting 21.22. -/
def F : Set (Fin n → ℤ) := {v | v - P.v₀ ∈ P.N}

/-- A parametrization by the subgroup, independent of any generators. -/
theorem mem_F_iff (v : Fin n → ℤ) :
    v ∈ P.F ↔ ∃ t ∈ P.N, v = P.v₀ + t := by
  constructor
  · exact fun hv => ⟨v - P.v₀, hv, (add_sub_cancel _ _).symm⟩
  · rintro ⟨t, ht, rfl⟩
    change P.v₀ + t - P.v₀ ∈ P.N
    rwa [add_sub_cancel_left]

/-- The translate is inhabited, even if none of its inputs can be repaired. -/
theorem origin_mem : P.v₀ ∈ P.F :=
  (P.mem_F_iff _).mpr ⟨0, P.N.zero_mem, (add_zero _).symm⟩

/-- The translation equation used in the lower bound of Theorem 21.23
holds with every possible input as origin. -/
theorem shape (x : P.F) (v : Fin n → ℤ) :
    v ∈ P.F ↔ v - x.val ∈ P.N.toIntSubmodule :=
  Correction.translate P.N.toIntSubmodule P.v₀ x v

/-- Matrix computation of the signed right hand side of (21.14). -/
theorem rhs_eq (v : Fin n → ℤ) : P.E.rhs v = P.b + P.B *ᵥ v := rfl

/-- The feasibility predicate quantifies over integral vectors. -/
theorem solvable_iff (v : Fin n → ℤ) :
    P.E.Solvable v ↔ ∃ h, P.D *ᵥ h = P.b + P.B *ᵥ v := Iff.rfl

/-- A successful reply specifies every coordinate of a single integer
solution of the displayed matrix equation. -/
theorem valid_some_iff (v : Fin n → ℤ) (h : Fin p → ℤ) :
    P.E.Valid v (some h) ↔ P.D *ᵥ h = P.b + P.B *ᵥ v := Iff.rfl

/-- The failure symbol is valid precisely outside the integer image. -/
theorem valid_none_iff (v : Fin n → ℤ) :
    P.E.Valid v none ↔ P.b + P.B *ᵥ v ∉ LinearMap.range P.D.mulVecLin :=
  P.E.valid_none_iff_notMem v

end Data
end SHIGURE.Correction.Integral
