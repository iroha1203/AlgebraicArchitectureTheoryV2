import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientLift

/-! # The sign of the connecting morphism in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

/-- A lift whose differential is the diagonal of a gives exactly the class of a. -/
theorem value (g : Alternating.Group (away 6)) (x : ℕ → Local) (a : ℕ → ℤ)
    (h : each gap x = g.val) (e : diff Local x = each diagonal a) :
    connecting (overlap g) = Pair.obstruction (diff ℤ) a := by
  rw [overlap_eq]
  exact short_exact.δ_apply 0 1 rfl (cycle g).val (cycle g).property
    ((Pair.source (diff Local)).symm x) (lift_image g x h)
    (Pair.row (diff ℤ) a).val (lift_d x a e) 2 ((ComplexShape.up ℤ).next_eq' rfl)

/-- In Chapter 11 the difference is left minus right and the corrections
have differential minus the defect. Negating those corrections gives
the lift with right-minus-left difference and positive differential. -/
theorem negative (g : Alternating.Group (away 6)) (x : ℕ → Local) (a : ℕ → ℤ)
    (h : -each gap x = g.val) (e : diff Local x = -each diagonal a) :
    connecting (overlap g) = Pair.obstruction (diff ℤ) a :=
  value g (-x) a (by rw [map_neg,h]) (by rw [map_neg,e,neg_neg])

end SHIGURE.Coefficient
