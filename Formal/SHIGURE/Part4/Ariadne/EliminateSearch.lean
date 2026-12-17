import Formal.SHIGURE.Part4.Ariadne.EliminateData
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Span.Defs

/-! # Pivot search in Theorem 11.7, step 5

The row discrepancy on the image of `D` is linear in the source vector.
Consequently the search can certify a whole row by testing a spanning list.
-/

namespace SHIGURE.Ariadne.Eliminate

universe o u v

variable {k : Type o} [Field k] {X : Type u} {Y : Type v}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (D : X →ₗ[k] Y) (T : Y →ₗ[k] X) [DecidableEq k] (cols : List X) (a : Y →ₗ[k] k)

/-- Theorem 11.7, step 5, API lemma for the `none` branch of `pick`.
The finite source basis supplies `span`. If the field zero test finds no pivot,
`advance` can retain `T` because the row already holds on the image of `D`. -/
theorem pick_none (span : Submodule.span k {x | x ∈ cols} = ⊤)
    (h : pick D T cols a = none) (z : X) : a (D (T (D z))) = a (D z) := by
  unfold pick at h
  have hk : Submodule.span k {x | x ∈ cols} ≤ LinearMap.ker (a.comp (D.comp (residual D T))) := by
    apply Submodule.span_le.mpr
    intro x hx
    apply LinearMap.mem_ker.mpr
    change a (D (residual D T x)) = 0
    exact Decidable.byContradiction fun hn => List.find?_eq_none.mp h x hx (decide_eq_true hn)
  rw [span] at hk
  have hz := LinearMap.mem_ker.mp (hk (Submodule.mem_top (x := z)))
  change a (D (z - T (D z))) = 0 at hz
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact hz.symm

/-- Theorem 11.7, step 5, API lemma for the `some` branch of `pick`.
The successful search uses the effective field zero test to certify that
the entry used as a divisor in `pivot` is nonzero. -/
theorem pick_some {x : X} (h : pick D T cols a = some x) : a (D (residual D T x)) ≠ 0 := by
  unfold pick at h
  have hp := List.find?_some h
  exact of_decide_eq_true hp

end SHIGURE.Ariadne.Eliminate
