import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualModelExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedActualModels

/-! # Actual nonlinear primitives inside and outside a degree chart

The independently supplied x²+p model has a quadratic coefficient chart and
does not have a linear one. Recovery retains its actual Part I model and its
required Law on every integer algebra. Degree is tested at the generic input.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.BoundedPrimitiveBasicExamples

open MvPolynomial ActualModelExamples

/-- The nullary zero has degree zero; every other primitive has bound two. -/
def quadraticBounds : PrimitiveDegreeBounds signature where
  total
    | .zero => 0
    | .mix => 2
    | .observe => 2
  quantity _ := 2

/-- The rank-one integer mixing polynomial is the state square plus the parameter, giving its degree
bound in Proposition 7.9(1). -/
private theorem mix_coefficient (j : Fin 1) :
    natural.coefficients.total .mix j =
      ((X ⟨⟨SortName.state, .here⟩, 0⟩ :
        MvPolynomial (InputCoordinate (sig := signature) (fun _ => 1)
          [SortName.state, SortName.parameter]) ℤ) ^ 2 +
        X ⟨⟨SortName.parameter, .there .here⟩, 0⟩) := rfl

/-- Read the state square from the single output coordinate to check the observation bound in
Proposition 7.9(1). -/
private theorem observe_coefficient (j : Fin 1) :
    natural.coefficients.total .observe j =
      (X ⟨⟨SortName.state, .here⟩, 0⟩ :
        MvPolynomial (InputCoordinate (sig := signature) (fun _ => 1) [SortName.state]) ℤ) ^ 2 := rfl

/-- The sole quantity has the same square polynomial, so its independent degree check in Proposition
7.9(1) uses degree two. -/
private theorem quantity_coefficient (q : Unit) (j : Fin 1) :
    natural.coefficients.quantity q j =
      (X ⟨⟨SortName.state, .here⟩, 0⟩ :
        MvPolynomial (InputCoordinate (sig := signature) (fun _ => 1) [SortName.state]) ℤ) ^ 2 := rfl

/-- The original independent natural primitives satisfy the quadratic bounds. -/
theorem natural_hasQuadraticBounds : natural.HasDegreeBounds quadraticBounds := by
  constructor
  · intro f j
    cases f with
    | mix =>
      rw [mem_restrictTotalDegree, mix_coefficient]
      exact (totalDegree_add _ _).trans (by simp only [totalDegree_X_pow, totalDegree_X]; decide)
    | zero => exact Submodule.zero_mem _
    | observe =>
      rw [mem_restrictTotalDegree, observe_coefficient, totalDegree_X_pow]
      exact le_rfl
  · intro q j
    rw [mem_restrictTotalDegree, quantity_coefficient, totalDegree_X_pow]
    exact le_rfl

/-- The full inverse chart reads the coefficient array of the independent model. -/
def quadraticCoefficients : BoundedPrimitiveCoefficientIndex (fun _ => 1) quadraticBounds → ℤ :=
  (boundedPrimitivePolynomialEquiv quadraticBounds).symm ⟨natural, natural_hasQuadraticBounds⟩

/-- Evaluating every coefficient recovers the original independent natural structure. -/
theorem quadraticCoefficients_recovers :
    (boundedPrimitivePolynomialEquiv quadraticBounds quadraticCoefficients).val = natural :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv quadraticBounds).apply_symm_apply
    ⟨natural, natural_hasQuadraticBounds⟩)

/-- The recovered primitives retain the actual Law rather than a separate polynomial AST. -/
def recoveredModel : NaturalModel ℤ theory (fun _ => 1) :=
  ⟨(boundedPrimitivePolynomialEquiv quadraticBounds quadraticCoefficients).val, by
    rw [quadraticCoefficients_recovers]
    exact natural_laws⟩

/-- Proposition 7.9(1) quadratic test. Reading back the bounded coefficients of the nonlinear
primitive identifies the original model on every test algebra. -/
theorem recoveredModel_eq : recoveredModel = model :=
  Subtype.ext quadraticCoefficients_recovers

/-- Every actual carrier input has the original nonlinear primitive value. -/
theorem recoveredModel_mix (S : Type) [CommRing S] [Algebra ℤ S] (x p : S) :
    (recoveredModel.evaluate S).obj.total .mix
      (Assignment.cons (fun _ => x) (Assignment.cons (fun _ => p) Assignment.empty)) 0 =
        x ^ 2 + p := by
  rw [recoveredModel_eq]
  exact model_mix S x p

/-- A genuinely smaller chart asks all primitive degrees to be at most one. -/
def linearBounds : PrimitiveDegreeBounds signature := ⟨fun _ => 1, fun _ => 1⟩

/-- The actual extracted quantity polynomial has quadratic coefficient one. -/
theorem quantity_quadratic_coefficient :
    coeff (Finsupp.single ⟨⟨SortName.state, .here⟩, 0⟩ 2)
      (natural.coefficients.quantity () 0) = 1 := by
  classical
  change coeff (Finsupp.single _ 2) ((X _ :
    MvPolynomial (InputCoordinate (sig := signature) (fun _ => 1) [SortName.state]) ℤ) ^ 2) = 1
  rw [coeff_X_pow]
  exact if_pos rfl

/-- Generic extraction excludes the actual nonlinear model from every linear chart. -/
theorem natural_not_hasLinearBounds : ¬ natural.HasDegreeBounds linearBounds := by
  intro bounded
  have h := bounded.2 () 0
  change ((X ⟨⟨SortName.state, .here⟩, 0⟩ :
    MvPolynomial (InputCoordinate (sig := signature) (fun _ => 1) [SortName.state]) ℤ) ^ 2)
      ∈ restrictTotalDegree _ ℤ 1 at h
  rw [mem_restrictTotalDegree, totalDegree_X_pow] at h
  exact (by decide : ¬ (2 : ℕ) ≤ 1) h

/-- No degree-one coefficient array recovers these primitives on all coefficient algebras. -/
theorem no_linear_array_recovers :
    ¬ ∃ c : BoundedPrimitiveCoefficientIndex (fun _ => 1) linearBounds → ℤ,
      (boundedPrimitivePolynomialEquiv linearBounds c).val = natural := by
  rintro ⟨c, hc⟩
  apply natural_not_hasLinearBounds
  rw [← hc]
  exact (boundedPrimitivePolynomialEquiv linearBounds c).property

/-- The required Law is the same literal equation in the actual Part I syntax. -/
def validEquations : Unit → ActualPolynomialEquation signature :=
  fun _ => ActualEquationBasicExamples.validEquation

/-- The new coefficient criterion accepts the independently supplied actual model and its Law. -/
def validSolution : BoundedEquationCoefficients ℤ (rank := fun _ => 1) validEquations quadraticBounds :=
  (boundedEquationModelEquiv validEquations quadraticBounds).symm
    ⟨model, natural_hasQuadraticBounds⟩

/-- The model's coefficient solution uses the very same nonlinear primitive array. -/
theorem validSolution_val : validSolution.val = quadraticCoefficients := rfl

/-- The all-Law correspondence recovers the original independent actual model. -/
theorem validSolution_recovers :
    (boundedEquationModelEquiv validEquations quadraticBounds validSolution).val = model :=
  congrArg Subtype.val ((boundedEquationModelEquiv validEquations quadraticBounds).apply_symm_apply
    ⟨model, natural_hasQuadraticBounds⟩)

/-- At every coefficient algebra the actual reconstructed operation is still x²+p. -/
theorem validSolution_model_mix (S : Type) [CommRing S] [Algebra ℤ S] (x p : S) :
    (boundedEquationModel validEquations quadraticBounds validSolution S).obj.total .mix
      (Assignment.cons (fun _ => x) (Assignment.cons (fun _ => p) Assignment.empty)) 0 =
        x ^ 2 + p := by
  change (((boundedEquationModelEquiv validEquations quadraticBounds validSolution).val).evaluate S
    ).obj.total .mix _ 0 = _
  rw [validSolution_recovers]
  exact model_mix S x p

/-- A different literal equation is not one of the model's satisfied Laws. -/
def falseEquations : Unit → ActualPolynomialEquation signature :=
  fun _ => ActualEquationBasicExamples.falseEquation

/-- The same bounded nonlinear coefficients fail the false Law's actual residual criterion. -/
theorem quadraticCoefficients_not_false_solution :
    ¬ ∀ i j ν, coeff ν ((falseEquations i).residual
      (boundedCoefficientStructure quadraticBounds quadraticCoefficients).toNatural j) = 0 := by
  intro zero
  let c : BoundedEquationCoefficients ℤ (rank := fun _ => 1) falseEquations quadraticBounds :=
    ⟨quadraticCoefficients, zero⟩
  have holds := boundedEquationModel_law falseEquations quadraticBounds c ℤ ()
  change ActualEquationBasicExamples.falseEquation.toLaw.Holds
    ((boundedCoefficientStructure quadraticBounds quadraticCoefficients).toNatural.toStructure ℤ)
      at holds
  have same : (boundedCoefficientStructure quadraticBounds quadraticCoefficients).toNatural =
      natural := quadraticCoefficients_recovers
  rw [same] at holds
  exact ActualEquationBasicExamples.falseEquation_not_holds holds

end SHIGURE.PolynomialRealizations.BoundedPrimitiveBasicExamples
