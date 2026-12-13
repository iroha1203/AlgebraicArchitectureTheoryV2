import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineMarkedEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineSchemePoints

/-! # Affine scheme points for the original shared parameter condition -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples.MarkedEndpoint

open CategoryTheory MvPolynomial PolynomialRealizations FinitePolynomialEndpointAffine
  FinitePolynomialEndpointEvaluation SemanticChanges.CompletionCandidates.GeneralQuadraticExamples

/-- The affine construction after Corollary 8.9 imposes the chosen equation and unit condition
on the forward parameter entry of the quadratic endpoint. -/
def markedChart : PolynomialEvaluationChart CoefficientRing :=
  conditionalChart quadraticSpec vertex endpointRank endpointModel
    parameterEvaluation chartEquation chartUnit

/-- For the chart after Corollary 8.9, the identity test over `Spec ℤ` selects integral points
satisfying both conditions on the parameter. -/
abbrev MarkedSchemePoint :=
  specOver (k := ℤ) ℤ ⟶ markedChart.schemeOverBase (R := ℤ)

/-- Test the marked entry against the equation and unit after Corollary 8.9 using the integral
point's own coefficient map. -/
private def good (x : AbsoluteMarkedPoint) : Prop :=
  letI : Algebra CoefficientRing ℤ := x.1.toRingHom.toAlgebra
  parameterValue x ∈ PolynomialEvaluationChart.valueLocus (k := CoefficientRing)
    chartEquation chartUnit ℤ

/-- Move a fiberwise predicate outside the dependent sum to combine the coefficient map and
admissible matrix tuple in (8.1). -/
private def sigmaConditionEquiv {I : Type*} {A : I → Type*}
    (P : (i : I) → A i → Prop) :
    (Σ i, {a : A i // P i a}) ≃ {x : Sigma A // P x.1 x.2} where
  toFun := fun ⟨i, ⟨a, h⟩⟩ => ⟨⟨i, a⟩, h⟩
  invFun := fun ⟨⟨i, a⟩, h⟩ => ⟨i, ⟨a, h⟩⟩
  left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- An actual affine scheme point recovers the original coefficient map and
the entire relative matrix tuple subject to the same finite equations and units. -/
private def schemeGoodPointEquiv : MarkedSchemePoint ≃ {x : AbsoluteMarkedPoint // good x} :=
  (markedChart.affineSchemePointEquiv (R := ℤ) (S := ℤ)).trans
    ((Equiv.sigmaCongrRight (fun f => by
      letI : Algebra CoefficientRing ℤ := f.toRingHom.toAlgebra
      exact goodPointEquiv quadraticSpec vertex endpointRank endpointModel
        parameterEvaluation chartEquation chartUnit)).trans
      (sigmaConditionEquiv (fun f x => good ⟨f, x⟩)))

/-- Read the entire original diagram and endpoint identification from a
point of the affine scheme over ℤ. -/
def schemeReadout (p : MarkedSchemePoint) : OriginalEndpoint :=
  absoluteEquiv (schemeGoodPointEquiv p).val

/-- For the chart after Corollary 8.9, the point equivalences reduce existence of an integral
lift to the equation and unit test on the recovered coordinates. -/
theorem schemeReadout_exists_iff (y : OriginalEndpoint) :
    (∃ p, schemeReadout p = y) ↔ good (absoluteEquiv.symm y) := by
  constructor
  · rintro ⟨p, equal⟩
    have h := congrArg absoluteEquiv.symm equal
    change absoluteEquiv.symm (absoluteEquiv (schemeGoodPointEquiv p).val) = _ at h
    rw [Equiv.symm_apply_apply] at h
    rw [← h]
    exact (schemeGoodPointEquiv p).property
  · intro h
    let x : {x : AbsoluteMarkedPoint // good x} := ⟨absoluteEquiv.symm y,h⟩
    refine ⟨schemeGoodPointEquiv.symm x, ?_⟩
    rw [schemeReadout, Equiv.apply_symm_apply]
    exact absoluteEquiv.apply_symm_apply y

/-- Use the marked point's coefficient algebra to express the chart test after Corollary 8.9 by the
original integral equation and unit. -/
private theorem good_iff_valueLocus (x : AbsoluteMarkedPoint) :
    good x ↔ parameterValue x ∈ PolynomialEvaluationChart.valueLocus
      parameterEquation parameterUnit ℤ := by
  letI : Algebra CoefficientRing ℤ := x.1.toRingHom.toAlgebra
  exact chart_locus_iff _

/-- The image of the affine scheme readout is cut out by the original
finite equation and unit on the actual marked carrier value. -/
theorem schemeReadout_exists_iff_valueLocus (y : OriginalEndpoint) :
    (∃ p, schemeReadout p = y) ↔
      parameterValue (absoluteEquiv.symm y) ∈
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit ℤ :=
  (schemeReadout_exists_iff y).trans (good_iff_valueLocus _)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples.MarkedEndpoint
