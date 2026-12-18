import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLift

/-! # A singular fiber has multiple lifts in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SimpleRoot
universe u v w t r z
open MvPolynomial

open scoped QuotientGroup
open Ideal.Quotient
namespace ChartTest

/-- The zero equation admits two distinct lifts as soon as the
ideal contains a nonzero element. -/
theorem singular {R : Type} [CommRing R] {N : Ideal R} {r : R} (hr : r ∈ N) (h : r ≠ 0) :
    ¬ ∃! b : Fin 1 → R, mk N ∘ b = 0 ∧ value (fun _ => 0) b = 0 := by
  intro e
  apply h
  have eq : (fun _ : Fin 1 => r) = (0 : Fin 1 → R) := e.unique
    ⟨funext fun _ => eq_zero_iff_mem.mpr hr,funext fun _ => map_zero _⟩
    ⟨funext fun _ => map_zero _,funext fun _ => map_zero _⟩
  exact congrFun eq 0

end ChartTest

end SHIGURE.SimpleRoot
