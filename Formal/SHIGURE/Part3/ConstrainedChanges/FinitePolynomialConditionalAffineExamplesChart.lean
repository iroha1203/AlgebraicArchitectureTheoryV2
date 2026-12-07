import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineExamples

/-! # Conditional chart reconstruction of the original quadratic endpoint -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples

open CategoryTheory MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialTotalTerminals GeneralQuadraticExamples
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAbsolute
  FinitePolynomialEndpointAffine FinitePolynomialEndpointEvaluation

private abbrev vertex : quadraticSpec.shape.Vertex := ()
private abbrev endpointRank := quadraticSpec.rank vertex
private abbrev endpointModel := fullSignDiagram.models vertex
private abbrev coefficientRing := BaseRing (R := ℤ) quadraticSpec

/-- Recover the actual endpoint of the full original diagram after the
identity coefficient change. -/
private def endpointAtIdentity :
    SemanticEndpointIso (S := ℤ) quadraticSpec vertex endpointRank endpointModel fullSignDiagram := by
  letI : IsEmpty (quadraticSpec.theory vertex).signature.Rel := quadraticSpec.relationEmpty vertex
  letI : IsEmpty (quadraticSpec.theory vertex).signature.Partial := quadraticSpec.partialEmpty vertex
  letI : Category (NaturalModels ℤ (quadraticSpec.theory vertex)) :=
    @NaturalModels.instCategory ℤ inferInstance (quadraticSpec.theory vertex)
      (quadraticSpec.relationEmpty vertex) (quadraticSpec.partialEmpty vertex)
  have h : endpointModel = endpointModel.baseChange (algebraMap ℤ ℤ) := by
    rw [Algebra.algebraMap_self, NaturalModel.baseChange_id]
  exact eqToIso (congrArg (fun M =>
    (⟨endpointRank,M⟩ : NaturalModels ℤ (quadraticSpec.theory vertex))) h)

/-- The original coefficient point and endpoint matrices are extracted from
the same real quadratic diagram, including all its original conditions. -/
private def originalPoint :
    AbsolutePoint (S := ℤ) quadraticSpec vertex endpointRank endpointModel :=
  (absolutePointEquiv (S := ℤ) quadraticSpec vertex endpointRank endpointModel).symm
    ⟨fullSignDiagram,endpointAtIdentity⟩

local instance : Algebra coefficientRing ℤ := originalPoint.1.toRingHom.toAlgebra

/-- The full native identification of the extracted coefficient point. -/
private def originalNativeIso :
    NativeEndpointIso quadraticSpec vertex endpointRank endpointModel (S := ℤ) :=
  pointIso quadraticSpec vertex endpointRank endpointModel originalPoint.2

/-- A uniform polynomial evaluation on the original component chart. -/
private def smokeEvaluation : Fin 1 → CoordinatePolynomial (R := ℤ) quadraticSpec vertex endpointRank :=
  fun _ => 1

private abbrev ValuePolynomial :=
  @MvPolynomial (Fin 1) coefficientRing (inferInstance : CommRing coefficientRing).toCommSemiring

private def valueVariable : ValuePolynomial := MvPolynomial.X (0 : Fin 1)

/-- The evaluated value is required to equal one. -/
private def smokeEquation : Fin 1 → ValuePolynomial :=
  fun _ => valueVariable - (1 : ValuePolynomial)

/-- Use the value itself as the unit condition in the positive case. -/
private def smokeUnit : Fin 1 → ValuePolynomial := fun _ => valueVariable

/-- Use the value minus one as the unit condition in the negative case. -/
private def smokeNonunit : Fin 1 → ValuePolynomial :=
  fun _ => valueVariable - (1 : ValuePolynomial)

private abbrev accepts := conditionalPointIsoEquiv (S := ℤ) quadraticSpec vertex endpointRank
  endpointModel smokeEvaluation smokeEquation smokeUnit
private abbrev rejects := conditionalPointIsoEquiv (S := ℤ) quadraticSpec vertex endpointRank
  endpointModel smokeEvaluation smokeEquation smokeNonunit

/-- A constant polynomial retains value one in the native coordinate readout. -/
private theorem smoke_native_value :
    nativeEvaluation quadraticSpec vertex endpointRank endpointModel smokeEvaluation originalNativeIso =
      (fun _ => (1 : ℤ)) := by
  funext j
  exact map_one _

/-- At the constant native value one, the specified equality and unit hold. -/
private theorem one_allowed :
    (fun _ : Fin 1 => (1 : ℤ)) ∈ PolynomialEvaluationChart.valueLocus (k := coefficientRing) smokeEquation smokeUnit ℤ := by
  constructor
  · intro j
    simp only [smokeEquation, valueVariable, map_sub, aeval_X, map_one, sub_self]
  · intro j
    simp only [smokeUnit, valueVariable, aeval_X, isUnit_one]

/-- At the same native value, the prescribed nonunit cannot supply an inverse. -/
private theorem one_excluded :
    (fun _ : Fin 1 => (1 : ℤ)) ∉ PolynomialEvaluationChart.valueLocus (k := coefficientRing) smokeEquation smokeNonunit ℤ := by
  intro condition
  have h := condition.2 (0 : Fin 1)
  exact not_isUnit_zero (by simpa only [smokeNonunit, valueVariable, map_sub, aeval_X, map_one, sub_self] using h)

/-- Reconstruct a point on the conditional affine chart and evaluate it
back to the entire original native identification. -/
theorem original_endpoint_realized_in_conditional_chart :
    ∃ p, (accepts p).val = originalNativeIso := by
  have good : NativeCondition quadraticSpec vertex endpointRank endpointModel smokeEvaluation
      smokeEquation smokeUnit originalNativeIso := by
    unfold NativeCondition
    rw [smoke_native_value]
    exact one_allowed
  let native := (⟨originalNativeIso,good⟩ :
    {α // NativeCondition quadraticSpec vertex endpointRank endpointModel
      smokeEvaluation smokeEquation smokeUnit α})
  exact ⟨accepts.symm native, congrArg Subtype.val (accepts.apply_symm_apply native)⟩

/-- No point of the second conditional affine chart realizes the same
native identification, because its designated unit evaluates to zero. -/
theorem original_endpoint_excluded_from_nonunit_chart :
    ¬ ∃ p, (rejects p).val = originalNativeIso := by
  rintro ⟨p, same⟩
  have good := (rejects p).property
  rw [same] at good
  unfold NativeCondition at good
  rw [smoke_native_value] at good
  exact one_excluded good

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples
