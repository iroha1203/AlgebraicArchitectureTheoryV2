import Mathlib.LinearAlgebra.Isomorphisms

/-! # The obstruction of an affine correction equation

Theorem 21.3. The same affine equation applies to a relative cochain
complex, an integer lattice or a choice of overwritten edges.

## Implementation notes

The input, the output correction and the residual live in independent
modules. Keeping the constant term separate makes differences linear.
The quotient and its image comparison are the ordinary module quotient
and first isomorphism theorem. None of this step uses a choice of basis.
-/

namespace SHIGURE

/-- Equations (21.1) and (21.14), before restricting to known inputs. -/
@[ext]
structure Correction (R V H Y : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] where
  /-- Differential on allowed corrections. -/
  D : H →ₗ[R] Y
  /-- Effective input operator. -/
  B : V →ₗ[R] Y
  /-- The signed residual at the origin. -/
  b : Y

namespace Correction

variable {R V H Y : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)

/-- Right hand side for this input. -/
def rhs (v : V) : Y := E.b + E.B v

/-- A displacement changes the right hand side by its linear part. -/
theorem rhs_add (v n : V) : E.rhs (v + n) = E.rhs v + E.B n := by
  rw [rhs, rhs, map_add, add_assoc]

/-- Differences of right hand sides do not involve the constant term. -/
theorem rhs_sub (v w : V) : E.rhs v - E.rhs w = E.B (v - w) := by
  rw [rhs, rhs, add_sub_add_left_eq_sub, map_sub]

/-- Solvability asks for an actual correction vector. -/
def Solvable (v : V) : Prop := ∃ h, E.D h = E.rhs v

/-- Only the original allowed correction image matters for solvability. -/
theorem solvable_iff_mem (v : V) :
    E.Solvable v ↔ E.rhs v ∈ LinearMap.range E.D := Iff.rfl

noncomputable section

/-- Residual class in the cokernel of the scoped differential. -/
def obstruction (v : V) : Y ⧸ LinearMap.range E.D :=
  (LinearMap.range E.D).mkQ (E.rhs v)

/-- The input operator followed by the quotient projection. -/
def direction : V →ₗ[R] Y ⧸ LinearMap.range E.D :=
  (LinearMap.range E.D).mkQ.comp E.B

/-- Theorem 21.3. The solvability test is equality of the class to zero. -/
theorem solvable_iff (v : V) : E.Solvable v ↔ E.obstruction v = 0 :=
  (E.solvable_iff_mem v).trans (Submodule.Quotient.mk_eq_zero (x := E.rhs v) _).symm

/-- A displacement is invisible to the residual class precisely when its
image can be canceled by an allowed correction. -/
theorem direction_eq_zero (n : V) :
    E.direction n = 0 ↔ E.B n ∈ LinearMap.range E.D :=
  Submodule.Quotient.mk_eq_zero _

/-- Equation (21.3) at an arbitrary base point. -/
theorem obstruction_add (v n : V) :
    E.obstruction (v + n) = E.obstruction v + E.direction n := by
  rw [obstruction, E.rhs_add, map_add]
  rfl

/-- Theorem 21.3, (21.3) at a solvable base point. -/
theorem obstruction_at {v : V} (hv : E.Solvable v) (n : V) :
    E.obstruction (v + n) = E.direction n := by
  rw [E.obstruction_add, (E.solvable_iff v).mp hv, zero_add]

/-- Difference formula, also for two insoluble inputs. -/
theorem obstruction_sub (v w : V) :
    E.obstruction v - E.obstruction w = E.direction (v - w) := by
  rw [obstruction, obstruction, ← map_sub, E.rhs_sub]
  rfl

/-- Equation (21.3) identifies the exact space of input displacements
seen through the obstruction. -/
def directionsEquiv :
    (V ⧸ LinearMap.ker E.direction) ≃ₗ[R] LinearMap.range E.direction :=
  E.direction.quotKerEquivRange

/-- The isomorphism evaluates on a representative by the given operator. -/
theorem directionsEquiv_mk (v : V) :
    (E.directionsEquiv (Submodule.Quotient.mk v)).val = E.direction v :=
  E.direction.quotKerEquivRange_apply_mk v

end
end Correction
end SHIGURE
