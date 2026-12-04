import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationResiduals
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermPolynomialSubstitution
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.DegenerateModelExamples

/-! # Actual equations, repeated parameters and strict binding

These examples use the actual Part I terms and the independently supplied
nonlinear operations. The coefficient criterion reconstructs the existing
natural model and rejects a false equation. Repeated occurrences of the
parameter sort retain distinct typed positions through strict `letBind`.
Nullary constants, zero rank and the zero coefficient ring use the same APIs.

## Implementation notes

The repeated-parameter expression is written directly in `Term`; the displayed
polynomial is extracted by the existing generic evaluator. No extra term syntax
or coefficient-based definition of the semantic operations is introduced.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.ActualEquationExamples

open MvPolynomial ActualModelExamples ActualEquationBasicExamples

/-- The general coefficient criterion reads the independently proved actual Law. -/
theorem validEquation_coeff_zero :
    ∀ j m, coeff m (validEquation.residual natural j) = 0 :=
  (validEquation.holds_all_iff_coeff_zero natural).1 validEquation_holds

/-- The all-algebra coefficient condition rejects the equation already false over ℤ. -/
theorem falseEquation_not_coeff_zero :
    ¬ (∀ j m, coeff m (falseEquation.residual natural j) = 0) := by
  intro zero
  exact falseEquation_not_holds
    ((falseEquation.holds_all_iff_coeff_zero natural).2 zero ℤ)

/-- In rank one, the rejected equation's sole residual is a nonzero polynomial. -/
theorem falseEquation_residual_ne_zero : falseEquation.residual natural 0 ≠ 0 := by
  intro zero
  apply falseEquation_not_holds
  apply (falseEquation.holds_all_iff_residual_zero natural).2 ?_ ℤ
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact zero

/-- Residual coefficients construct an actual natural model of the literal equation family. -/
def validEquationModel :
    NaturalModel ℤ (equationTheory (fun _ : Unit => validEquation)) (fun _ => 1) :=
  naturalModelOfResidualCoefficients (fun _ : Unit => validEquation) natural
    (fun _ => validEquation_coeff_zero)

/-- The coefficient-based constructor recovers the independently defined nonlinear model. -/
theorem validEquationModel_eq_model : validEquationModel = model := by
  apply Subtype.ext
  rfl

/-- The polynomial-model equivalence also recovers that same primitive natural structure. -/
theorem validEquation_polynomial_equiv_val :
    (equationModelPolynomialEquiv (fun _ : Unit => validEquation)
      ⟨natural.coefficients, by
        rw [NaturalStructure.toNatural_coefficients]
        exact fun _ => validEquation_coeff_zero⟩).val = natural := by
  exact natural.toNatural_coefficients

/-- The reconstructed actual model keeps the original nonlinear state operation. -/
theorem validEquationModel_mix (S : Type) [CommRing S] [Algebra ℤ S] (x p : S) :
    ((validEquationModel.evaluate S).obj.total .mix
      (Assignment.cons (fun _ => x) (Assignment.cons (fun _ => p) Assignment.empty))) 0 =
      x ^ 2 + p := rfl

/-- One state and two independently positioned parameters form the repeated-sort context. -/
abbrev repeatedContext : List signature.SortType := [.state, .parameter, .parameter]

/-- The free state coordinate in the repeated-sort context. -/
def stateCoordinate : InputCoordinate (sig := signature) (fun _ => 1) repeatedContext :=
  ⟨⟨.state, .here⟩, 0⟩

/-- The first parameter position is retained separately from the second. -/
def firstParameterCoordinate : InputCoordinate (sig := signature) (fun _ => 1) repeatedContext :=
  ⟨⟨.parameter, .there .here⟩, 0⟩

/-- The second parameter position remains free under the later state binder. -/
def secondParameterCoordinate : InputCoordinate (sig := signature) (fun _ => 1) repeatedContext :=
  ⟨⟨.parameter, .there (.there .here)⟩, 0⟩

/-- The initializer uses the first of the two parameter occurrences. -/
def repeatedInit : Term signature repeatedContext .state :=
  Term.app (sig := signature) (.total .mix)
    (Term.argsCons (sig := signature) (Γ := repeatedContext) (.var .here)
      (Term.argsCons (sig := signature) (Γ := repeatedContext)
        (.var (.there .here)) Term.argsNil))

/-- The body uses its bound state and the second original parameter occurrence. -/
def repeatedBody : Term signature (.state :: repeatedContext) .state :=
  Term.app (sig := signature) (.total .mix)
    (Term.argsCons (sig := signature) (Γ := .state :: repeatedContext) (.var .here)
      (Term.argsCons (sig := signature) (Γ := .state :: repeatedContext)
        (.var (.there (.there (.there .here)))) Term.argsNil))

/-- The actual strict term is `let z = mix(x,p₁) in mix(z,p₂)`. -/
def repeatedLet : Term signature repeatedContext .state :=
  .letBind repeatedInit repeatedBody

/-- The generic binder theorem applies to the original repeated-sort strict term. -/
theorem repeatedLet_bind_polynomial (j : Fin 1) :
    natural.termPolynomial repeatedLet j =
      bind₁ (natural.typedSubstitution repeatedInit) (natural.termPolynomial repeatedBody j) :=
  natural.termPolynomial_letBind repeatedInit repeatedBody j

/-- Extraction retains both free parameters and substitutes the bound state polynomial. -/
theorem repeatedLet_polynomial (j : Fin 1) :
    natural.termPolynomial repeatedLet j =
      ((X stateCoordinate : MvPolynomial
        (InputCoordinate (sig := signature) (fun _ => 1) repeatedContext) ℤ) ^ 2 +
          X firstParameterCoordinate) ^ 2 + X secondParameterCoordinate := rfl

/-- The original evaluator has the same nested nonlinear value on every integer algebra. -/
theorem repeatedLet_totalValue (S : Type) [CommRing S] [Algebra ℤ S] (x p₁ p₂ : S)
    (j : Fin 1) :
    repeatedLet.totalValue (natural.toStructure S)
      (Assignment.cons (fun _ => x)
        (Assignment.cons (fun _ => p₁) (Assignment.cons (fun _ => p₂) Assignment.empty))) j =
      (x ^ 2 + p₁) ^ 2 + p₂ := rfl

/-- The nullary fixture has no relation symbols, directly from its signature. -/
local instance nullaryRelIsEmpty : IsEmpty DegenerateModelExamples.nullarySignature.Rel :=
  ⟨Empty.elim⟩

/-- The nullary fixture has no partial symbols, directly from its signature. -/
local instance nullaryPartialIsEmpty : IsEmpty DegenerateModelExamples.nullarySignature.Partial :=
  ⟨Empty.elim⟩

/-- A closed actual term applies the nullary total symbol in the empty context. -/
def nullaryTerm : Term DegenerateModelExamples.nullarySignature [] () :=
  Term.app (sig := DegenerateModelExamples.nullarySignature) (.total ())
    (Term.argsNil (sig := DegenerateModelExamples.nullarySignature) (Γ := []))

/-- Nullary extraction in the empty context gives the original constant coefficient. -/
theorem nullaryTerm_polynomial (R : Type) [CommRing R] (c : R) :
    (DegenerateModelExamples.nullaryNatural R c).termPolynomial nullaryTerm 0 = C c := rfl

/-- The closed actual evaluator sends the nullary constant along the algebra map. -/
theorem nullaryTerm_totalValue (R : Type) [CommRing R] (c : R)
    (S : Type) [CommRing S] [Algebra R S] :
    nullaryTerm.totalValue ((DegenerateModelExamples.nullaryNatural R c).toStructure S)
      Assignment.empty 0 = algebraMap R S c := rfl

/-- Nonzero nullary coefficients survive extraction of the actual closed term. -/
theorem nullaryTerm_one_polynomial_ne_zero :
    (DegenerateModelExamples.nullaryNatural ℤ 1).termPolynomial nullaryTerm 0 ≠ 0 := by
  rw [nullaryTerm_polynomial, map_one]
  exact one_ne_zero

/-- The general equation criterion accepts rank zero by eliminating output coordinates. -/
theorem falseEquation_zeroRank_holds (S : Type) [CommRing S] [Algebra ℤ S] :
    falseEquation.toLaw.Holds
      ((DegenerateModelExamples.zeroRankNatural ℤ signature).toStructure S) := by
  apply (falseEquation.holds_all_iff_coeff_zero
    (DegenerateModelExamples.zeroRankNatural ℤ signature)).2 ?_ S
  intro j
  exact Fin.elim0 j

/-- Scalar reduction to the zero ring makes every residual coefficient vanish. -/
theorem falseEquation_zeroRing_coeff_zero :
    ∀ j m, coeff m (falseEquation.residual
      (natural.baseChange (Int.castRingHom (ZMod 1))) j) = 0 := by
  intro j m
  exact Subsingleton.elim _ _

/-- The same coefficient criterion proves the actual Law after reduction to the zero ring. -/
theorem falseEquation_zeroRing_holds (S : Type) [CommRing S] [Algebra (ZMod 1) S] :
    falseEquation.toLaw.Holds
      ((natural.baseChange (Int.castRingHom (ZMod 1))).toStructure S) :=
  (falseEquation.holds_all_iff_coeff_zero _).2 falseEquation_zeroRing_coeff_zero S

end SHIGURE.PolynomialRealizations.ActualEquationExamples
