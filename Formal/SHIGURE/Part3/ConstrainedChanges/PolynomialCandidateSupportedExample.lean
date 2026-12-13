import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedExtras
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminalExamples

/-! # Testing the retained equation and unit of Theorem 8.6

## Implementation notes

The original nonlinear edge has two fixed reducts and a parameter
on its target. The proper contexts omit the observation coefficient
of `omittedObservationCoordinate_not_retained`. Varying just the
parameter preserves the original edge and shared identities. A test
on a semantic diagram already satisfying the extra locus would exclude
the failing parameter values.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open MvPolynomial SemanticChanges.CompletionCandidates

/-- Test input for Definition 8.5. Keep the given nonlinear models,
their shared sorts and their generator while varying the independent
integral parameter before imposing its extra conditions. -/
def varyingParameter (a : ℤ) : NaturalDiagramData finiteSpec ℤ :=
  { naturalData with parameters := fun _ _ => a }

/-- Example for Theorem 8.6. The existing proper contexts satisfy
Construction 7.5 and retain the fixed names and the support of both
polynomials of Definition 8.5. Read the selected array on these contexts. -/
def properParameterReadout (a : ℤ) : contextSpec.RawData ℤ :=
  selectedRawData finiteSpec properU pathTrees proper_closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport (varyingParameter a).readout

/-- Test of Theorem 8.6, step 5. The retained unit polynomial of
Definition 8.5 still evaluates to the independent scalar, including
when this value fails to be a unit in the coefficient ring. -/
theorem properParameterReadout_unitValue (a : ℤ) :
    aeval (properParameterReadout a).coordinates (contextSpec.unitValue ()) = a := by
  refine (selectedRawData_aeval finiteSpec properU pathTrees proper_closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport (varyingParameter a).readout
    (finiteSpec.unitValue ()) (unitSupport ())).trans ?_
  exact MvPolynomial.aeval_X (R := ℤ) (varyingParameter a).readout.coordinates parameterCoordinate

/-- Test of Theorem 8.6, step 5. The original equation X − 1 = 0
and unit condition of Definition 8.5 characterize the same single
parameter after the observation has been dropped by Construction 7.5. -/
theorem properParameterReadout_extra_iff (a : ℤ) :
    (properParameterReadout a).OriginalExtraConditions ↔ a = 1 := by
  refine (selectedRawData_extra_iff finiteSpec properU pathTrees proper_closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport (varyingParameter a).readout).trans ?_
  constructor
  · intro h
    have eq := h.equation ()
    have polynomial : finiteSpec.extraEquation () =
        (X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ) - 1 := rfl
    rw [polynomial, map_sub, aeval_X, map_one] at eq
    exact sub_eq_zero.mp eq
  · intro h
    subst a
    exact ⟨diagram.equations, diagram.units⟩

/-- Positive test of Theorem 8.6, steps 3 and 5. The original diagram
has parameter one. The two inverse records of Definition 8.5 are
compared after re-extraction in the proper context of Construction 7.5. -/
theorem properParameterReadout_positive :
    ∃ z : (properParameterReadout 1).OriginalExtraWitness, z.inverse () = 1 := by
  let z := ((properParameterReadout_extra_iff 1).mpr rfl).toWitness
  let w : (varyingParameter 1).readout.OriginalExtraWitness :=
    ⟨diagram.equations, diagram.toCandidate.unitInverse, diagram.toCandidate.unitEquation⟩
  refine ⟨z, ?_⟩
  exact (selectedRawData_inverse finiteSpec properU pathTrees proper_closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport (varyingParameter 1).readout
    (properParameterReadout 1) (selectedRawData_entry finiteSpec properU pathTrees proper_closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport (varyingParameter 1).readout)
    w z ()).trans diagram_unitInverse

/-- Negative tests of Theorem 8.6. In the same integral model and
proper contexts, zero fails the unit test of Definition 8.5, while
minus one is a unit and fails the retained equation. -/
theorem properParameterReadout_negative :
    ¬ IsUnit (aeval (properParameterReadout 0).coordinates (contextSpec.unitValue ())) ∧
    IsUnit (aeval (properParameterReadout (-1)).coordinates (contextSpec.unitValue ())) ∧
    ¬ (properParameterReadout (-1)).OriginalExtraConditions := by
  rw [properParameterReadout_unitValue, properParameterReadout_unitValue,
    properParameterReadout_extra_iff]
  exact ⟨not_isUnit_zero, isUnit_one.neg, by decide⟩

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
