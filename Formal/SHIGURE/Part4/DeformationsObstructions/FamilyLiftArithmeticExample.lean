import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftArithmetic
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingExample

/-!
# Two scalar Laws on the same nonlinear change

Use the rank-one change with a quadratic quantity of Proposition 7.9.
Both endpoint models and the state matrix over the residue field are
identical in the two tests. The scalar Law is the only difference.
-/

noncomputable section
namespace SHIGURE.FamilyLift.ScalarTest
open PolynomialRealizations RealizationFamilies SquareZero
open PolynomialRealizations.ActualModelExamples PolynomialRealizations.MovingPrimitiveBasicExamples
  PolynomialRealizations.BoundedPrimitiveBasicExamples

/-- Compare the sum of two copies of the state with a scalar multiple. -/
def law (c : ℤ) (_ : Unit) : ArithmeticEquation ℤ signature :=
  ⟨[.state], .state, .add (.var .here) (.var .here), .smul c (.var .here)⟩

/-- Every endpoint satisfies the doubled state identity over every test algebra. -/
theorem double {R : Type} [CommRing R] (p : NaturalStructure R signature (fun _ => 1)) :
    p.satisfiesLaw (algebraMap ℤ R) (law 2 ()).2.2 := by
  intro S _ _ x
  funext j
  change x .here j + x .here j = algebraMap R S (algebraMap ℤ R 2) * x .here j
  rw [map_ofNat, map_ofNat, two_mul]

/-- In characteristic two, the zero multiple passes the same universal test. -/
theorem zero (p : NaturalStructure (ZMod 2) signature (fun _ => 1)) :
    p.satisfiesLaw (algebraMap ℤ (ZMod 2)) (law 0 ()).2.2 := by
  intro S _ _ x
  funext j
  change x .here j + x .here j =
    algebraMap (ZMod 2) S (algebraMap ℤ (ZMod 2) 0) * x .here j
  rw [← two_mul, ← map_ofNat (algebraMap (ZMod 2) S) 2, show (2 : ZMod 2) = 0 by decide,
    map_zero, map_zero, map_zero]

/-- Test the state one over the ring of the proposed lift itself. -/
theorem failure (p : NaturalStructure (ZMod 4) signature (fun _ => 1)) :
    ¬ p.satisfiesLaw (algebraMap ℤ (ZMod 4)) (law 0 ()).2.2 := by
  intro h
  have e := congrFun (h (ZMod 4) ⟨fun _ _ => 1⟩) 0
  change (1 : ZMod 4) + 1 =
    algebraMap (ZMod 4) (ZMod 4) (algebraMap ℤ (ZMod 4) 0) * 1 at e
  rw [map_zero, map_zero, zero_mul] at e
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) e

/-- The same integer change supplies both endpoints and the identity comparison. -/
def lifted : ArithmeticMovingPoint validEquations validEquations quadraticBounds quadraticBounds
    fixedData (law 2) (law 2) (ZMod 4) :=
  ⟨ArithmeticMovingExample.point.mapTestAlgebra validEquations validEquations
    quadraticBounds quadraticBounds fixedData (Algebra.ofId ℤ (ZMod 4)),
    fun _ => double _, fun _ => double _⟩

/-- The reduction for the doubled Law. -/
def ordinary := ArithmeticMovingPoint.mapTestAlgebra validEquations validEquations
  quadraticBounds quadraticBounds fixedData (law 2) (law 2) lifted modTwo

/-- The very same reduction also satisfies the zero Law on the target. -/
def restrictive : ArithmeticMovingPoint validEquations validEquations quadraticBounds
    quadraticBounds fixedData (law 2) (law 0) (ZMod 2) :=
  ⟨ordinary.val, ordinary.property.1, fun _ => zero _⟩

/-- Only the target Law changes, and it reverses the obstruction test. -/
theorem contrast :
    obstruction modTwo (arithmeticMovingEquiv validEquations validEquations
      quadraticBounds quadraticBounds fixedData (law 2) (law 2)) ordinary
      MarkedLift.surjective_modTwo = 0 ∧
    obstruction modTwo (arithmeticMovingEquiv validEquations validEquations
      quadraticBounds quadraticBounds fixedData (law 2) (law 0)) restrictive
      MarkedLift.surjective_modTwo ≠ 0 := by
  constructor
  · exact (arithmeticZero validEquations validEquations quadraticBounds quadraticBounds
      fixedData (law 2) (law 2) modTwo ordinary MarkedLift.surjective_modTwo four_square).mpr
        ⟨⟨lifted, rfl⟩⟩
  · intro h
    obtain ⟨x⟩ := (arithmeticZero validEquations validEquations quadraticBounds quadraticBounds
      fixedData (law 2) (law 0) modTwo restrictive MarkedLift.surjective_modTwo four_square).mp h
    exact failure x.val.val.target.val (x.val.property.2 ())

end SHIGURE.FamilyLift.ScalarTest
