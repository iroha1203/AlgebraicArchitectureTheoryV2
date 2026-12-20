import Formal.SHIGURE.Part6.RepairObservation.Effective.Block
import Formal.SHIGURE.Part6.RepairObservation.Effective.Slack

/-! # Joint equations for selected answers and hidden displacements

Proposition 21.9 and Theorem 21.25, elimination matrix.

## Implementation notes

The same matrix is used for the selected answer equations and for
the homogeneous system. Its first coordinates are parameters of the
original input directions. Projection by the original T discards the
slack coordinates. This projection can have a kernel.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith LocalVisibility.Affine
universe r j
variable {R : Type r} [CommRing R] {n p q k : ℕ} {J : Type j} [LinearOrder J]
variable (P : Data R n p q k) (O : Rows R J n) (S : Finset J)

/-- Matrix with blocks of observed input generators and negated moduli. -/
def system : Mat R S.card (k + S.card) :=
  difference (O.matrix S * P.T) (O.moduli S)

/-- The selected reply vector translated by the observed origin. -/
def values (y : J → R) : Fin S.card → R :=
  Rows.restrict S y - O.matrix S *ᵥ P.v₀

/-- Project parameter and slack coordinates to an input displacement. -/
def project (d : ℕ) : Mat R n (k + d) := difference P.T 0

/-- A lifted solution supplies an input in the original coordinates. -/
def input {d : ℕ} (x : Fin (k + d) → R) : Fin n → R :=
  P.point (headRows x)

/-- Matrix multiplication on any lifted vector. -/
theorem system_mulVec (x : Fin (k + S.card) → R) :
    P.system O S *ᵥ x =
      O.matrix S *ᵥ (P.T *ᵥ headRows x) - O.moduli S *ᵥ tailRows x := by
  rw [system, difference_mulVec, Matrix.mulVec_mulVec]

/-- Discarding all auxiliary variables keeps the actual input displacement. -/
theorem project_mulVec {d : ℕ} (x : Fin (k + d) → R) :
    P.project d *ᵥ x = P.T *ᵥ headRows x :=
  difference_zero_mulVec _ _

/-- The affine system recovers exactly the intended original answer equations. -/
theorem system_iff (y : J → R) (x : Fin (k + S.card) → R) :
    P.system O S *ᵥ x = P.values O S y ↔
      O.matrix S *ᵥ P.input x - O.moduli S *ᵥ tailRows x = Rows.restrict S y := by
  rw [system_mulVec, values, eq_sub_iff_add_eq, input, point_eq, Matrix.mulVec_add,
    add_comm (O.matrix S *ᵥ P.v₀), add_sub_right_comm]

end SHIGURE.Correction.Effective.Data
