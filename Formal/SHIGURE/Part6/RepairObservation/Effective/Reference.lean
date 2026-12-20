import Formal.SHIGURE.Part6.RepairObservation.Effective.Data
import Formal.SHIGURE.Part6.RepairObservation.Effective.Block

/-! # Solvable reference input and correction coordinates

Proposition 21.9, first stage, and Theorem 21.25.

## Implementation notes

Substituting the affine presentation into the joint system produces
the two column blocks D and −BT. A solution supplies both an input
and a correction. Conversely every solvable input lifts to this system
through any parameter representing that input.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith LocalVisibility.Affine
universe r
variable {R : Type r} [CommRing R] {n p q k : ℕ} (P : Data R n p q k)

/-- Coefficient matrix of the reference system in Theorem 21.25. -/
def joint : Mat R q (p + k) := difference P.D (P.B * P.T)

/-- Read off the original input and correction. -/
def restore (x : Fin (p + k) → R) : (Fin n → R) × (Fin p → R) :=
  (P.point (tailRows x), headRows x)

/-- The reference system enforces exactly the original correction equation. -/
theorem joint_iff (x : Fin (p + k) → R) :
    P.joint *ᵥ x = P.target P.v₀ ↔ P.E.D (P.restore x).2 = P.E.rhs (P.restore x).1 := by
  change difference P.D (P.B * P.T) *ᵥ x = P.target P.v₀ ↔
    P.D *ᵥ headRows x = P.target (P.point (tailRows x))
  rw [difference_mulVec, sub_eq_iff_eq_add, point_eq, target, target,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Existence in the reference system is exactly existence of a solvable input. -/
theorem joint_exists_iff :
    (∃ x, P.joint *ᵥ x = P.target P.v₀) ↔ ∃ v ∈ P.F, P.E.Solvable v := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(P.restore x).1, P.point_mem _, _, (P.joint_iff x).mp hx⟩
  · rintro ⟨v, hv, h, hh⟩
    obtain ⟨z, rfl⟩ := (P.mem_F_iff v).mp hv
    refine ⟨Fin.append h z, (P.joint_iff _).mpr ?_⟩
    simpa only [restore, headRows_append, tailRows_append] using hh

end SHIGURE.Correction.Effective.Data
