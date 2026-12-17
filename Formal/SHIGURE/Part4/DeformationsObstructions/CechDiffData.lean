import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverCoefficients
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The alternating differential of the ordered Čech complex in Section 12.4 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} (M : Coeff.{u,v,w} U) {n : ℕ}

/-- The alternating sum of restrictions at an ordered intersection. -/
def delta (n : ℕ) : Cochains M n →+ Cochains M (n+1) where
  toFun x s := ∑ i : Fin (n+2), (-1 : ℤ)^i.val • component M s i x
  map_zero' := by ext s; simp
  map_add' x y := by ext s; simp [smul_add,Finset.sum_add_distrib]

/-- Evaluate the differential without changing representatives. -/
theorem delta_apply (x : Cochains M n) (s : Simplex I (n+1)) :
    delta M n x s = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • component M s i x := rfl

/-- Restrict a cochain from any ordered subtuple with a known inclusion. -/
def atFace (x : Cochains M n) {A : Region U} (s : Simplex I n) (h : A ≤ overlap U s) :
    sections M A := res M h (x s)

/-- Equal subtuples give literally equal restricted values, even when
the inclusion proofs were obtained from different factorizations. -/
theorem atFace_eq (x : Cochains M n) {A : Region U} {s t : Simplex I n}
    (h : A ≤ overlap U s) (k : A ≤ overlap U t) (e : s = t) :
    atFace M x s h = atFace M x t k := by
  subst t
  rfl

end SHIGURE.Cech
