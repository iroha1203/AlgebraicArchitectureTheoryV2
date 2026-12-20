import Formal.SHIGURE.Part6.OverwritePareto.Network.Laws
import Mathlib.LinearAlgebra.Prod

/-! # Common replacements and additional constraints in Theorem 21.28

## Implementation notes

For the same written values, the only change in (21.20) along a
direction is the effective input term. This yields the common-output
criterion on an entire translate. Extra affine constraints can be
adjoined as a product of targets with the same input and output maps.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
variable (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))

include align in
/-- Starting at one valid input, the same concrete values work after
a displacement exactly when its effective input term vanishes. -/
theorem laws_add_iff (a : ↥K → A) (v n : P) (h : D.Laws K a v) :
    D.Laws K a (v + n) ↔ D.overwriteB K n = 0 := by
  rw [D.laws_iff K align, (D.laws_iff K align a v).mp h, map_add, ← add_assoc,
    eq_comm, add_eq_left]

include align in
/-- Theorem 21.28 on an affine family with a solution at its origin.
No finiteness of the direction set is required. -/
theorem common_iff (N : Submodule R P) (v : P) (a : ↥K → A) (h : D.Laws K a v) :
    (∃ b, ∀ n ∈ N, D.Laws K b (v + n)) ↔ ∀ n ∈ N, D.overwriteB K n = 0 := by
  constructor
  · rintro ⟨b, hb⟩ n hn
    have hv : D.Laws K b v := by simpa only [add_zero] using hb 0 N.zero_mem
    exact (D.laws_add_iff K align b v n hv).mp (hb n hn)
  · exact fun hz => ⟨a, fun n hn => (D.laws_add_iff K align a v n h).mpr (hz n hn)⟩

include align in
/-- Example 21.29. Overwriting all variable internal components leaves
a common replacement when the retained terms vanish along the family. -/
theorem common_of_retained (N : Submodule R P) (v : P) (a : ↥K → A) (h : D.Laws K a v)
    (hc : ∀ n ∈ N, D.C n = 0) (ht : ∀ n ∈ N, ∀ e ∉ K, D.T n e = 0) :
    ∀ n ∈ N, D.Laws K a (v + n) :=
  fun n hn => (D.laws_add_iff K align a v n h).mpr
    (D.overwriteB_eq_zero K n (hc n hn) (ht n hn))

include align in
/-- Theorem 21.28, extra affine constraints. Stacking the specified rows
with (21.20) retains precisely the permitted concrete replacements. -/
theorem laws_with_constraints {Y : Type*} [AddCommGroup Y] [Module R Y]
    (L : (↥K → A) →ₗ[R] Y) (b : Y) (B : P →ₗ[R] Y) (a : ↥K → A) (v : P) :
    D.Laws K a v ∧ L a = b + B v ↔
      (D.overwriteD K).prod L a = (D.overwriteBase K, b) + (D.overwriteB K).prod B v := by
  rw [D.laws_iff K align, Prod.ext_iff]
  exact Iff.rfl

end SHIGURE.Ariadne.Network.Primitives
