import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # First quadrant double complexes with commuting differentials (C.1)

## Implementation notes

The double complex itself is a mathlib chain complex of chain complexes.
For its totalization we give explicit module coordinates instead of the
abstract coproduct in `HomologicalComplex₂.total`. In degree n the support
condition leaves only the n+1 positions (i,n-i) for i ≤ n. This permits
lifting one coordinate at a time and reading the edge map as evaluation
at (n,0) without transporting terms between equal degree indices.
-/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory
universe u

/-- Two nonnegative chain degrees. The outer degree is horizontal. -/
abbrev Grid (R : Type u) [CommRing R] :=
  ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ

namespace Grid
variable {R : Type u} [CommRing R] (K : Grid R)

/-- The module at a bidegree. -/
abbrev cell (i j : ℕ) := (K.X i).X j

/-- The outer differential at a fixed vertical degree. -/
abbrev h (i j : ℕ) : K.cell (i+1) j →ₗ[R] K.cell i j := ((K.d (i+1) i).f j).hom

/-- The inner differential at a fixed horizontal degree. -/
abbrev v (i j : ℕ) : K.cell i (j+1) →ₗ[R] K.cell i j := ((K.X i).d (j+1) j).hom

/-- Two successive horizontal steps give zero. -/
theorem hh (i j : ℕ) (x : K.cell (i+2) j) : K.h i j (K.h (i+1) j x) = 0 := by
  have e := congrArg (fun g => HomologicalComplex.Hom.f g j) (K.d_comp_d (i+2) (i+1) i)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x

/-- Two successive vertical steps give zero. -/
theorem vv (i j : ℕ) (x : K.cell i (j+2)) : K.v i j (K.v i (j+1) x) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((K.X i).d_comp_d (j+2) (j+1) j)) x

/-- The outer differential is a chain map in the inner coordinate. -/
theorem hv (i j : ℕ) (x : K.cell (i+1) (j+1)) :
    K.h i j (K.v (i+1) j x) = K.v i j (K.h i (j+1) x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((K.d (i+1) i).comm (j+1) j).symm) x

/-- A degree n element is supported on the finite diagonal i+j=n.
All off-diagonal coordinates are zero, avoiding transports of elements. -/
def diagonal (n : ℕ) : Submodule R (∀ i j, K.cell i j) where
  carrier := {x | ∀ i j, i+j ≠ n → x i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy i j hij
    exact (congrArg₂ (· + ·) (hx i j hij) (hy i j hij)).trans (add_zero _)
  smul_mem' := by
    intro a x hx i j hij
    exact (congrArg (a • ·) (hx i j hij)).trans (smul_zero _)

end Grid
end SHIGURE.Transitivity
