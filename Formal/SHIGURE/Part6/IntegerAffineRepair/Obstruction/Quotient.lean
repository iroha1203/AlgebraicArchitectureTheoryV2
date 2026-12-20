import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Kernel
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Surjective
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The integer cokernel and its obstruction group

Theorem 21.25, the isomorphism induced by (21.17).

## Implementation notes

The inverse sends an obstruction to the class of an explicit integer
representative. This works even when there is no additive section in
the original lattice. The construction also applies to the two-row
matrix of Example 21.26 with its displayed diagonal coordinates.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p)

/-- The cokernel in (21.17), with the actual integral image. -/
abbrev Cokernel := (Fin q → ℤ) ⧸ LinearMap.range D.mulVecLin

/-- Pass a homomorphism and a representative function to the cokernel
when the kernel is exactly the correction image. -/
def equivOfSection {A : Type*} [AddCommGroup A] (f : (Fin q → ℤ) →ₗ[ℤ] A)
    (rep : A → Fin q → ℤ) (hker : LinearMap.ker f = LinearMap.range D.mulVecLin)
    (hrep : ∀ z, f (rep z) = z) : Cokernel D ≃ₗ[ℤ] A where
  toLinearMap := (LinearMap.range D.mulVecLin).liftQ f hker.ge
  invFun z := Submodule.Quotient.mk (rep z)
  left_inv x := by
    refine Submodule.Quotient.induction_on _ x ?_
    intro b
    apply (Submodule.Quotient.eq _).mpr
    change rep (f b) - b ∈ LinearMap.range D.mulVecLin
    rw [← hker, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (hrep (f b))
  right_inv z := hrep z

/-- Theorem 21.25. The obstruction map induces an integral linear
isomorphism from the cokernel to the group in (21.17). -/
def cokernelEquiv : Cokernel D ≃ₗ[ℤ] Gamma D :=
  equivOfSection D (omega D) (representative D) (ker_omega D) (omega_representative D)

/-- The induced isomorphism acts by the prescribed formula on every class. -/
theorem cokernelEquiv_mk (b : Fin q → ℤ) :
    cokernelEquiv D (Submodule.Quotient.mk b) = omega D b := rfl

/-- The inverse is computed by undoing the row transformation after
lifting the residues and appending the free coordinates. -/
theorem cokernelEquiv_symm (g : Gamma D) :
    (cokernelEquiv D).symm g = Submodule.Quotient.mk (representative D g) := rfl

end SHIGURE.IntegerAffineRepair.Obstruction
