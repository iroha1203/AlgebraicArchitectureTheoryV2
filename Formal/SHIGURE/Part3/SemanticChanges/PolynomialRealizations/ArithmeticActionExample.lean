import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticActionMap
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingExample

/-! # Comparison reconstruction on a nonlinear integral model -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticMovingExample

open CategoryTheory ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples

local notation "F" => arithmeticActionEquivalence validEquations validEquations
  quadraticBounds quadraticBounds fixedData (laws 2) (laws 2)
local notation "B" => arithmeticComparisonMap validEquations validEquations
  quadraticBounds quadraticBounds fixedData (laws 2) (laws 2)
local notation "U" => arithmeticActionMap validEquations validEquations
  quadraticBounds quadraticBounds fixedData (laws 2) (laws 2)

/-- This object of the action groupoid has the independently given quadratic model. -/
def basedPoint : ArithmeticAction validEquations validEquations quadraticBounds quadraticBounds
    fixedData (laws 2) (laws 2) ℤ :=
  (⟨point, endpoints.1⟩ : ArithmeticMovingPoint validEquations validEquations quadraticBounds
    quadraticBounds fixedData (laws 2) (laws 2) ℤ)

/-- Reconstruction after reduction modulo two agrees with reduction of every comparison. -/
theorem reduce_arrow (f : basedPoint ⟶ basedPoint) :
    let g := Algebra.ofId ℤ (ZMod 2)
    (F (ZMod 2)).functor.map ((U g).map f) = (B g).map ((F ℤ).functor.map f) := by
  let g := Algebra.ofId ℤ (ZMod 2)
  exact (F (ZMod 2)).functor.map_preimage ((B g).map ((F ℤ).functor.map f))

/-- A failure of the target Law prevents the original point entering the groupoid. -/
theorem cannot_recover_bad_target
    (p : ArithmeticBased validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 1) ℤ) :
    (arithmeticBasedObject validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 1) ℤ p).point ≠ point := by
  let q : ArithmeticMovingPoint validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 1) ℤ := p
  change q.val ≠ point
  intro h
  apply endpoints.2.2
  rw [← h]
  exact q.property

end SHIGURE.PolynomialRealizations.ArithmeticMovingExample
