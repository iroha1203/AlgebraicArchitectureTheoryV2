import Formal.SHIGURE.Part6.ObservationRevision.Cokernel
import Formal.SHIGURE.Part6.ObservationRevision.KernelDecomposition
import Mathlib.Algebra.DirectSum.Module

/-! # Direct sums in (19.6)

## Implementation notes

The factors used by the solver are ordinary finite tuples. The
canonical equivalence with mathlib's direct sum preserves each
coordinate injection. For the kernel we specify the image of each
generator in the original ambient module.
-/

namespace SHIGURE.Smith.Form

open Matrix DirectSum
universe u
variable {R : Type u} [CommRing R] [IsDomain R] {m n : ℕ}
  {D : Arithmetic R} {A : Mat R m n} (f : Form D A)

/-- The free lines map to the trailing columns of V. -/
theorem kernel_sum :
    ∃ e : (⨁ _ : Fin (n - f.diag.rank), R) ≃ₗ[R] LinearMap.ker A.mulVecLin,
      ∀ j, (e (lof R _ (fun _ => R) j 1)).val =
        f.change.right.val *ᵥ Pi.single (trailing f.diag.cols j) 1 := by
  obtain ⟨e, _, he⟩ := f.kernel_decomposition
  refine ⟨(linearEquivFunOnFintype R _ (fun _ => R)).trans e, fun j => ?_⟩
  rw [LinearEquiv.trans_apply, linearEquivFunOnFintype_lof, he]

/-- A direct sum of cyclic factors together with the free zero-row part. -/
noncomputable def cokerSum : Coker A ≃ₗ[R]
    (⨁ i, f.Residue i) × (Fin (m - f.diag.rank) → R) :=
  f.cokerEquiv.trans (LinearEquiv.prodCongr
    (linearEquivFunOnFintype R _ f.Residue).symm (LinearEquiv.refl R _))

/-- Reading the sum coordinates of the class of b agrees with the projection. -/
theorem cokerSum_mk (b : Fin m → R) :
    ((linearEquivFunOnFintype R _ f.Residue) (f.cokerSum (Submodule.Quotient.mk b)).1,
      (f.cokerSum (Submodule.Quotient.mk b)).2) = f.obstruction b := by
  rw [cokerSum, LinearEquiv.trans_apply, f.cokerEquiv_mk]
  simp

end SHIGURE.Smith.Form
