import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso

/-! # Cocycles and actual module cohomology for Theorem 13.5

## Implementation notes

Use linear representatives in the given coefficient ring so that
the product, kernel and cokernel can all use Appendix C.4 directly.
The comparison with mathlib cohomology follows the representative
calculation for abelian groups in Chapter 11.
-/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex
variable {R : Type u} [CommRing R] (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)

/-- The kernel of the outgoing differential at degree i. -/
abbrev Closed := (X.d i (i+1)).hom.ker

/-- Send a closed cochain to the cycles object of the complex. -/
def cycle (x : Closed X i) : X.cycles i :=
  X.cyclesMk x.val (i+1) ((ComplexShape.up ℤ).next_eq' rfl) x.property

/-- The underlying cochain is unchanged. -/
theorem cycle_val (x : Closed X i) : X.iCycles i (cycle X i x) = x.val :=
  X.i_cyclesMk _ _ _ _

/-- The canonical linear map to the cohomology module. -/
def project : Closed X i →ₗ[R] X.homology i where
  toFun x := X.homologyπ i (cycle X i x)
  map_add' x y := by
    have e : cycle X i (x+y) = cycle X i x + cycle X i y := by
      apply (ModuleCat.mono_iff_injective (X.iCycles i)).mp inferInstance
      rw [map_add,cycle_val,cycle_val,cycle_val]
      rfl
    rw [e,map_add]
  map_smul' a x := by
    have e : cycle X i (a • x) = a • cycle X i x := by
      apply (ModuleCat.mono_iff_injective (X.iCycles i)).mp inferInstance
      rw [map_smul,cycle_val,cycle_val]
      rfl
    rw [e,map_smul]
    rfl

end SHIGURE.Milnor
