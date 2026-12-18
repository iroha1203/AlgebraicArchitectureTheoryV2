import Formal.SHIGURE.Part6.ObservationRevision.ObstructionKernel
import Formal.SHIGURE.Part6.ObservationRevision.QuotientSurjection

/-! # The cokernel isomorphism of (19.6)

## Implementation notes

Apply the first isomorphism theorem to the obstruction map. The
isomorphism depends only on the chosen Smith form and acts on the
class of every new right-hand side by the same projection. Computing
the solvability test does not use the inverse of this isomorphism.
-/

namespace SHIGURE.Smith.Form
open Matrix
universe u
variable {R : Type u} [CommRing R] [IsDomain R] {m n : ℕ} {D : Arithmetic R}
  {A : Mat R m n} (f : Form D A)

/-- The cokernel of the original matrix as a finite direct sum in coordinates. -/
noncomputable def cokerEquiv : Coker A ≃ₗ[R] f.Factors :=
  (Submodule.quotEquivOfEq _ _ f.ker_obstruction.symm).trans
    (f.obstruction.quotKerEquivOfSurjective f.obstruction_surjective)

/-- On a representative, compute the residues and free rows of Ub. -/
theorem cokerEquiv_mk (b : Fin m → R) :
    f.cokerEquiv (Submodule.Quotient.mk b) = f.obstruction b := by
  rw [cokerEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- A successful update is exactly one with zero class in the fixed cokernel. -/
theorem class_zero (b : Fin m → R) :
    (Submodule.Quotient.mk b : Coker A) = 0 ↔ f.Consistent b := by
  rw [← f.cokerEquiv.map_eq_zero_iff, f.cokerEquiv_mk, f.obstruction_eq_zero]

end SHIGURE.Smith.Form
