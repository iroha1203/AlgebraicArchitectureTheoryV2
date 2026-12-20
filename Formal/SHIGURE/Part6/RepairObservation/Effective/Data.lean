import Formal.SHIGURE.Part6.RepairObservation.Linear.Output
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Transform
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Finite coordinates for correction and observation

Proposition 21.9 and Theorem 21.25, common input format.

## Implementation notes

The family is given by an origin and any matrix of generators. No
independence, injectivity or solvability is included in these inputs.
The equation and predicates used for specifications are those of
Theorem 21.3 and (21.4). Computations act directly on the matrices.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith
universe r j

/-- Original equation and the nonempty input translate. -/
@[ext]
structure Data (R : Type r) (n p q k : ℕ) where
  /-- Matrix of allowed corrections. -/
  D : Mat R q p
  /-- Matrix of input variation. -/
  B : Mat R q n
  /-- Constant right hand side. -/
  b : Fin q → R
  /-- Origin of the input family. -/
  v₀ : Fin n → R
  /-- Columns generating the input directions. -/
  T : Mat R n k

/-- Observation rows with a modulus for each label. Zero denotes exact
equality. Over the integers positive moduli give residue observations. -/
@[ext]
structure Rows (R : Type r) (J : Type j) (n : ℕ) where
  /-- Coefficients of the original questions. -/
  A : Matrix J (Fin n) R
  /-- Coefficient of the slack variable for this question. -/
  m : J → R

namespace Data

variable {R : Type r} [CommRing R] {n p q k : ℕ} (P : Data R n p q k)

/-- The correction equation in the original modules. -/
def E : Correction R (Fin n → R) (Fin p → R) (Fin q → R) :=
  ⟨P.D.mulVecLin, P.B.mulVecLin, P.b⟩

/-- Direction module of the input translate. -/
def N : Submodule R (Fin n → R) := LinearMap.range P.T.mulVecLin

/-- The nonempty family of inputs. -/
def F : Set (Fin n → R) := {v | v - P.v₀ ∈ P.N}

/-- Input parametrization with arbitrary generators. -/
def point (z : Fin k → R) : Fin n → R := P.v₀ + P.T *ᵥ z

/-- Evaluation of the affine parametrization on the supplied generators. -/
theorem point_eq (z : Fin k → R) : P.point z = P.v₀ + P.T *ᵥ z := rfl

/-- Right hand side computed in the original coordinates. -/
def target (v : Fin n → R) : Fin q → R := P.b + P.B *ᵥ v

/-- Equation (21.14) on a single input. -/
theorem target_eq (v) : P.target v = P.E.rhs v := rfl

/-- Direction membership, including redundant generators. -/
theorem mem_N_iff (u) : u ∈ P.N ↔ ∃ z, P.T *ᵥ z = u := Iff.rfl

/-- The affine translate is precisely the image of the parametrization. -/
theorem mem_F_iff (v) : v ∈ P.F ↔ ∃ z, v = P.point z := by
  change v - P.v₀ ∈ P.N ↔ _
  rw [mem_N_iff]
  exact exists_congr fun z => by rw [eq_sub_iff_add_eq, add_comm, eq_comm, point]

/-- Any parameter gives an input, independently of correction feasibility. -/
theorem point_mem (z) : P.point z ∈ P.F := (P.mem_F_iff _).mpr ⟨z, rfl⟩

/-- The origin belongs to the input translate. -/
theorem origin_mem : P.v₀ ∈ P.F := by
  change P.v₀ - P.v₀ ∈ P.N
  rw [sub_self]
  exact P.N.zero_mem

end Data
end SHIGURE.Correction.Effective
