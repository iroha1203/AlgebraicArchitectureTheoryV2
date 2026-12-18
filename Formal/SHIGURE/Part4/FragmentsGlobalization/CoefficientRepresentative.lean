import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientValue
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryInjection

/-! # Reading the right component of the coefficient lift at two -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

/-- Every homogeneous overlap sequence admits a local lift with a
common integer differential. -/
theorem lift (g : Alternating.Group (away 6)) :
    ∃ x : ℕ → Local, ∃ a : ℕ → ℤ,
      each gap x = g.val ∧ diff Local x = each diagonal a := by
  obtain ⟨x,h⟩ := each_onto g.val
  obtain ⟨a,ha⟩ := (exact_product (diff Local x)).mp
    (by rw [← comm,h]; exact g.property)
  exact ⟨x,a,h,ha.symm⟩

/-- The right component of every lift is 2-adically integral. Its
recurrence over the 2-adic integers computes the series for a. -/
theorem right (x : ℕ → Local) (a : ℕ → ℤ) (h : diff Local x = each diagonal a) :
    (Binary.total a : ℚ_[2]) = ((x 0).2.val : ℚ_[2]) := by
  choose z hz using fun n => Binary.odd (x n).2
  have e (n : ℕ) : z n - 2 * z (n+1) = a n := by
    apply Subtype.ext
    rw [PadicInt.coe_sub,PadicInt.coe_mul,hz,hz,PadicInt.coe_intCast]
    have hn : (x n).2.val - 2 * (x (n+1)).2.val = (a n : ℚ) :=
      congrArg (fun t : Local => t.2.val) (congrFun h n)
    have he := congrArg (fun t : ℚ => (t : ℚ_[2])) hn
    push_cast at he
    exact he
  rw [Binary.initial a z e,hz]

/-- Negating the left component gives the dyadic correction. -/
theorem represents (g : Alternating.Group (away 6)) (x : ℕ → Local) (a : ℕ → ℤ)
    (h : each gap x = g.val) (e : diff Local x = each diagonal a) :
    Binary.Represents (g.val 0) (Binary.total a) := by
  refine ⟨-(x 0).1,?_⟩
  rw [right x a e,← h]
  change ((x 0).2.val : ℚ_[2]) = (((x 0).2.val - (x 0).1.val : ℚ) : ℚ_[2]) -
    ((-(x 0).1.val : ℚ) : ℚ_[2])
  rw [Rat.cast_sub,Rat.cast_neg,sub_neg_eq_add,sub_add_cancel]

end SHIGURE.Coefficient
