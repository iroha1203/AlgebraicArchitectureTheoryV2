import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Generators
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot

/-! # Linear conditions on a finitely generated lattice (Lemma 21.24)

## Implementation notes

Write x = x₀ + Tt, allowing redundant or no generators. Substitution in
Cx = d gives a system on the parameters. Its whole solution family maps
back through T. The procedure uses no basis hypothesis on T, so the returned
directions may also have redundant columns. This is the format of (18.1).
-/

namespace SHIGURE.Smith

open Matrix
universe u
variable {R : Type u} [CommRing R] {m n k : ℕ}

/-- Finite affine data before eliminating any of the parameters in (18.1). -/
structure System (R : Type u) (m n k : ℕ) where
  /-- Base point of the given coset. -/
  origin : Fin n → R
  /-- Generators, not necessarily independent. -/
  generators : Mat R n k
  /-- Linear constraints on the original coordinates. -/
  constraints : Mat R m n
  /-- Right-hand side of the constraints. -/
  target : Fin m → R

namespace System

variable (S : System R m n k)

/-- The coefficient matrix in parameter coordinates. -/
def matrix : Mat R m k := S.constraints * S.generators

/-- Translate the equations by the base point. -/
def rhs : Fin m → R := S.target - S.constraints *ᵥ S.origin

/-- Return to the original lattice or affine space. -/
def point (t : Fin k → R) : Fin n → R := S.origin + S.generators *ᵥ t

/-- This condition keeps the original coordinate and the parameter witness. -/
def Admits (x : Fin n → R) : Prop :=
  (∃ t, x = S.point t) ∧ S.constraints *ᵥ x = S.target

/-- The reduced equation describes exactly the admissible parameters. -/
theorem parameter_iff (t) : S.matrix *ᵥ t = S.rhs ↔ S.constraints *ᵥ S.point t = S.target := by
  rw [matrix, rhs, point, Matrix.mulVec_add, Matrix.mulVec_mulVec, eq_sub_iff_add_eq, add_comm]

/-- Every admitted point has a parameter satisfying the reduced system. -/
theorem admits_iff (x) : S.Admits x ↔ ∃ t, S.matrix *ᵥ t = S.rhs ∧ x = S.point t := by
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    exact ⟨t, (S.parameter_iff _).mpr h, rfl⟩
  · rintro ⟨t, h, rfl⟩
    exact ⟨⟨_, rfl⟩, (S.parameter_iff _).mp h⟩

variable [IsDomain R] [DecidableEq R] (D : Strategy R)

/-- The reduction is computed from the matrix of the specified system. -/
def form : Form D.toArithmetic S.matrix := D.reduce S.matrix

/-- The test of (19.5) on the substituted equation is necessary and sufficient. -/
theorem exists_iff :
    (∃ x, S.Admits x) ↔ (S.form D).Consistent S.rhs := by
  rw [← (S.form D).exists_iff]
  exact ⟨fun ⟨x, hx⟩ => ((S.admits_iff x).mp hx).imp fun _ h => h.1,
    fun ⟨t, ht⟩ => ⟨_, (S.admits_iff _).mpr ⟨t, ht, rfl⟩⟩⟩

/-- Solve the equations on the parameters and return an original point. -/
def solve : Option (Fin n → R) :=
  ((S.form D).solve S.rhs).map S.point

/-- Failure certifies that no point of the coset satisfies the constraints. -/
theorem solve_none_iff : S.solve D = none ↔ ¬ ∃ x, S.Admits x := by
  rw [solve, Option.map_eq_none_iff, Form.solve_none_iff, Form.exists_iff, S.exists_iff D]

/-- A returned point has both a parameter witness and the prescribed target. -/
theorem solve_some {x} (h : S.solve D = some x) : S.Admits x := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (S.admits_iff _).mpr ⟨t, (S.form D).solve_some _ ht, rfl⟩

/-- Generators of all differences of admitted points for a consistent system. -/
def directions : Mat R n (k - (S.form D).diag.rank) :=
  S.generators * (S.form D).kernelMatrix

/-- Full affine parametrization, including lattices with redundant generators. -/
theorem all_points {x₀} (h : S.Admits x₀) (x) :
    S.Admits x ↔ ∃ t, x = x₀ + S.directions D *ᵥ t := by
  obtain ⟨a, ha, rfl⟩ := (S.admits_iff _).mp h
  rw [S.admits_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := ((S.form D).affine_iff _ ha u).mp hu
    exact ⟨t, by rw [point, point, directions, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨a + (S.form D).kernelMatrix *ᵥ t, ((S.form D).affine_iff _ ha _).mpr ⟨t, rfl⟩, ?_⟩
    rw [point, point, directions, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- The integer decision in Lemma 21.24 applied to the lattice presentation of (18.1). -/
theorem integer_none_iff (L : System ℤ m n k) :
    L.solve integerStrategy = none ↔ ¬ ∃ x, L.Admits x :=
  L.solve_none_iff _

/-- The field variant in Theorem 18.3 uses elimination with unit pivots. -/
theorem field_none_iff {K : Type u} [Field K] [DecidableEq K] (L : System K m n k) :
    L.solve (fieldStrategy K) = none ↔ ¬ ∃ x, L.Admits x :=
  L.solve_none_iff _

end System
end SHIGURE.Smith
