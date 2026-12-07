import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineExamples

/-! # The finite equality and unit condition on the original sign witness -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialSupportedTerminals FinitePolynomialDiagramComparisonExamples GeneralQuadraticExamples
  ActualModelExamples

private abbrev locusFamily := fun _ : Discrete PUnit.{1} => quadraticSpec
private abbrev locusShape := quadraticSpec.shape
private abbrev locusSame := fun _ : Discrete PUnit.{1} => (rfl : quadraticSpec.shape = locusShape)
private abbrev locusIndex := constantOriginalDiagramIndex quadraticSpec (Discrete PUnit.{1})

local instance : Groupoid (IndexedSemanticDiagram locusFamily (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) locusFamily locusShape locusSame locusIndex

private abbrev locusEndpoint :=
  FinitePolynomialConditional.endpoint (R := ℤ) locusFamily locusShape locusSame locusIndex homEdge .source

/-- Read the single actual shared parameter coordinate. Points on the other
sorts cannot satisfy the condition that this coordinate be one. -/
def parameterScalar (p : PolynomialIndexedPoints.Points ℤ fixed.of) : Fin 1 → ℤ :=
  fun _ => match p with
  | ⟨SortName.parameter, x⟩ => x (0 : Fin 1)
  | ⟨SortName.state, _⟩ | ⟨SortName.value, _⟩ => 0

/-- The marked coordinate is required to equal one. -/
def parameterEquation : Fin 1 → MvPolynomial (Fin 1) ℤ :=
  fun _ => MvPolynomial.X 0 - 1

/-- The same coordinate is required to be invertible. -/
def parameterUnit : Fin 1 → MvPolynomial (Fin 1) ℤ :=
  fun _ => MvPolynomial.X 0

/-- The same finite equation and unit used by the affine chart API cut out
exactly the original specified marked point. -/
private theorem parameter_locus_iff (p : PolynomialIndexedPoints.Points ℤ fixed.of) :
    parameterScalar p ∈ PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit ℤ ↔
      p ∈ allowed := by
  constructor
  · intro h
    have root := h.1 (0 : Fin 1)
    change MvPolynomial.aeval (parameterScalar p) (MvPolynomial.X 0 - 1) = 0 at root
    rw [map_sub, MvPolynomial.aeval_X, map_one, sub_eq_zero] at root
    rcases p with ⟨sort,x⟩
    cases sort with
    | state => exact (zero_ne_one root).elim
    | value => exact (zero_ne_one root).elim
    | parameter =>
      change (⟨SortName.parameter,x⟩ : PolynomialIndexedPoints.Points ℤ fixed.of) = pin targetDiagram
      change x (0 : Fin 1) = 1 at root
      apply congrArg (fun v : Fin 1 → ℤ =>
        (⟨SortName.parameter,v⟩ : PolynomialIndexedPoints.Points ℤ fixed.of))
      funext j
      simpa only [Fin.eq_zero j] using root
  · intro h
    change p = pin targetDiagram at h
    subst p
    constructor
    · intro j
      change MvPolynomial.aeval (parameterScalar (pin targetDiagram)) (MvPolynomial.X 0 - 1) = 0
      rw [map_sub, MvPolynomial.aeval_X, map_one]
      exact sub_self (1 : ℤ)
    · intro j
      change IsUnit (MvPolynomial.aeval (parameterScalar (pin targetDiagram)) (MvPolynomial.X 0))
      rw [MvPolynomial.aeval_X]
      exact isUnit_one

/-- The original target with its identity identification satisfies both
finite conditions, with its retained record and shared point. -/
theorem marked_target_in_finite_locus :
    parameterScalar (value (endpointFiberObj locusEndpoint fixed targetDiagram (Iso.refl _))) ∈
      PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit ℤ :=
  (parameter_locus_iff _).mpr target_accepted

/-- The marked value of the actual identity endpoint is the constant vector one. -/
theorem marked_target_value_locus :
    (fun _ : Fin 1 => (1 : ℤ)) ∈ PolynomialEvaluationChart.valueLocus
      parameterEquation parameterUnit ℤ := by
  have h := marked_target_in_finite_locus
  rw [target_accepted] at h
  exact h

/-- The same finite conditions exclude the original source paired with the
genuine external sign identification. -/
theorem marked_source_outside_finite_locus :
    parameterScalar (value (endpointFiberObj locusEndpoint fixed sourceDiagram signIdentification)) ∉
      PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit ℤ :=
  fun h => source_rejected ((parameter_locus_iff _).mp h)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples
