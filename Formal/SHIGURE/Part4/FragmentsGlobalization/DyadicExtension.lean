import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicResolution
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The primitive extension of Proposition 13.7

## Implementation notes

Use the graph of the negative functional together with the positive
relation map. Reversing just the constant component would reverse the
cocycle obtained by lifting the free resolution.
-/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating
namespace Extension
variable (a : ℕ → ℤ)

/-- Evaluate the sequence of row constants on a finite linear combination. -/
def evaluate : F ℤ →ₗ[ℤ] ℤ := Finsupp.lift ℤ ℤ ℕ a

/-- Evaluation at a generator returns the original integer. -/
theorem evaluate_e (n : ℕ) : evaluate a (e ℤ n) = a n := by
  simp [evaluate,e]

/-- The relations have negative constant component and positive free component. -/
def relations : F ℤ →ₗ[ℤ] ℤ × F ℤ := (-evaluate a).prod (b ℤ)

/-- The quotient of the two summands by the generated relations. -/
abbrev E := (ℤ × F ℤ) ⧸ LinearMap.range (relations a)

/-- Quotient projection. -/
def project : (ℤ × F ℤ) →ₗ[ℤ] E a := (LinearMap.range (relations a)).mkQ

/-- The distinguished copy of the integers. -/
def includeInt : ℤ →ₗ[ℤ] E a := (project a).comp (LinearMap.inl _ _ _)

/-- Chosen lifts of the free generators. -/
def sectionMap : F ℤ →ₗ[ℤ] E a := (project a).comp (LinearMap.inr _ _ _)

/-- Every element is the sum of its two projected components. -/
theorem project_pair (m : ℤ) (x : F ℤ) :
    project a (m,x) = includeInt a m + sectionMap a x := by
  change project a (m,x) = project a (m,0) + project a (0,x)
  rw [← map_add]
  simp

end Extension

end SHIGURE.Dyadic
