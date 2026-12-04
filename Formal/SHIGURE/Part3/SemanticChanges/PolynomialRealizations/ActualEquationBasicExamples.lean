import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationBase
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualModelExamples

/-! # A genuine equation and a false equation of the nonlinear model

The examples compare the original term AST, its extracted polynomial and an
actual integer input. They precede the general coefficient-vanishing theorem.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.ActualEquationBasicExamples

open MvPolynomial ActualModelExamples

/-- The required quantity/dynamics Law retains its original typed terms. -/
def validEquation : ActualPolynomialEquation signature :=
  ⟨[.state], .state, quantityTerm, mixAtZero⟩

/-- The new equation syntax refers to exactly the original required Law. -/
theorem validEquation_toLaw : validEquation.toLaw = theory.law () := rfl

/-- The original model proves the actual Law on every coefficient algebra. -/
theorem validEquation_holds (S : Type) [CommRing S] [Algebra ℤ S] :
    validEquation.toLaw.Holds (natural.toStructure S) := natural_laws S ()

/-- Its extracted residual is genuinely zero as a polynomial. -/
theorem validEquation_residual_zero (j : Fin 1) : validEquation.residual natural j = 0 := by
  change ((X ⟨⟨SortName.state, .here⟩, 0⟩ :
    MvPolynomial (InputCoordinate (sig := signature) (fun _ => 1) [SortName.state]) ℤ) ^ 2) -
      (X ⟨⟨SortName.state, .here⟩, 0⟩ ^ 2 + 0) = 0
  rw [add_zero, sub_self]

/-- An alternative literal equation does not follow from the model's Laws. -/
def falseEquation : ActualPolynomialEquation signature :=
  ⟨[.state], .state, mixAtZero, .var .here⟩

/-- The false equation has the expected nonzero universal residual X²-X. -/
theorem falseEquation_residual (j : Fin 1) :
    falseEquation.residual natural j =
      (X ⟨⟨SortName.state, .here⟩, 0⟩ :
        MvPolynomial (InputCoordinate (sig := signature) (fun _ => 1) [SortName.state]) ℤ) ^ 2 -
          X ⟨⟨SortName.state, .here⟩, 0⟩ := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  change (X _ ^ 2 + 0) - X _ = _
  rw [add_zero]
  rfl

/-- The actual integer model refutes the Law at state two. -/
theorem falseEquation_not_holds : ¬ falseEquation.toLaw.Holds (natural.toStructure ℤ) := by
  intro holds
  have h := (Law.holds_equality_totalValue_iff mixAtZero (.var .here) _).1 holds
    (Assignment.cons (fun _ => (2 : ℤ)) Assignment.empty)
  have point := congrFun h 0
  exact (by decide : (4 : ℤ) ≠ 2) point

end SHIGURE.PolynomialRealizations.ActualEquationBasicExamples
