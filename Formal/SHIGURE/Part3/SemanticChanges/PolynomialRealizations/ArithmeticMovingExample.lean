import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingPoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticBasicExamples

/-! # Two independent Law tests on a genuine nonlinear moving change -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticMovingExample

open ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples
  MovingSemanticBasicExamples RealizationFamilies

/-- The quantity is the nonlinear operation x ↦ x² of the original model. -/
def square : PolynomialTerm ℤ signature [.state] .state :=
  .quantity () (fun i => .var i.2)

/-- Test the variable coefficient in x² + x² = c x² over all algebras. -/
def laws (c : ℤ) (_ : Unit) : ArithmeticEquation ℤ signature :=
  ⟨[.state], .state, .add square square, .smul c square⟩

/-- The original moving change, read over the integer test algebra. -/
def point : MovingTestSemanticPoint (S := ℤ) validEquations validEquations
    quadraticBounds quadraticBounds fixedData :=
  identitySemanticPoint.transport (by
    apply MovingFixedData.ext (D := fixedData)
      (E := fixedData.baseChange (algebraMap ℤ ℤ)) rfl rfl
    exact (NaturalStructure.baseChange_id _).symm)

/-- The doubled square satisfies the law by the module arithmetic over each test algebra. -/
theorem positive : natural.satisfiesLaw (algebraMap ℤ ℤ) ((laws 2 ()).2.2) := by
  intro S _ _ x
  funext j
  change (x .here 0) ^ 2 + (x .here 0) ^ 2 =
    algebraMap ℤ S (algebraMap ℤ ℤ 2) * (x .here 0) ^ 2
  simp [two_mul]

/-- The same quantity fails the unit coefficient test already over the integers. -/
theorem negative : ¬ natural.satisfiesLaw (algebraMap ℤ ℤ) ((laws 1 ()).2.2) := by
  intro h
  have e := congrFun (h ℤ ⟨fun _ _ => 1⟩) 0
  change (1 : ℤ) ^ 2 + 1 ^ 2 = algebraMap ℤ ℤ (algebraMap ℤ ℤ 1) * 1 ^ 2 at e
  norm_num at e

/-- The two endpoint tests distinguish a failure on either side. -/
theorem endpoints :
    point.SatisfiesLaws validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 2) ∧
    (¬ point.SatisfiesLaws validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 1) (laws 2)) ∧
    (¬ point.SatisfiesLaws validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 1)) := by
  exact ⟨⟨fun _ => positive, fun _ => positive⟩, fun h => negative (h.1 ()), fun h => negative (h.2 ())⟩

/-- Use the nonlinear independent point to obtain an actual point of the new quotient. -/
def liftPoint :
    ArithmeticMovingRing validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 2) →ₐ[ℤ] ℤ :=
  (arithmeticMovingEquiv validEquations validEquations quadraticBounds quadraticBounds
    fixedData (laws 2) (laws 2)).symm ⟨point, endpoints.1⟩

/-- The lift retains the complete original point, not just the value of the quantity. -/
theorem liftPoint_recovers :
    (arithmeticMovingEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 2) liftPoint).val = point :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- Changing only the target Law rules out all lifts of this independent point. -/
theorem no_target_lift (q : ArithmeticMovingRing validEquations validEquations quadraticBounds
    quadraticBounds fixedData (laws 2) (laws 1) →ₐ[ℤ] ℤ) :
    (arithmeticMovingEquiv validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 1) q).val ≠ point := by
  intro e
  apply endpoints.2.2
  rw [← e]
  exact Subtype.property _

end SHIGURE.PolynomialRealizations.ArithmeticMovingExample
