import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChangingUnitExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraWitnessUniqueness

/-! # The inverse variable through a signed whole comparison and back

## Implementation notes

In Theorem 8.6 the unit condition is invariant under a change of frame,
while the unit value can change. Reconstruct the witness on the changed
raw coordinates using only the source record and the GL matrices.
The independent destination candidate then checks the result against
its own stored inverse. Use the actual coefficient functor on the
nonlinear comparison so the computation applies to every ℤ-algebra.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateChangingUnitExample

open MvPolynomial SemanticChanges.CompletionCandidates

variable {R : Type} [CommRing R] [Algebra ℤ R]

/-- Theorem 8.6, coefficient transport of the whole comparison, including
the shared and fixed sorts and both retained parameters. -/
def signOver (f : ℤ →ₐ[ℤ] R) :
    WholeDiagramMatrixComparison (positive.toCandidate.mapCoefficients f).toSemantic
      (negative.toCandidate.mapCoefficients f).toSemantic :=
  WholeDiagramMatrixComparison.ofNative
    ((semanticDiagramCoefficientFunctor (P := signedSpec) f).map signComparison.toNative)

/-- Definition 8.5 supplies the starting record from all original
equations and the stored inverse of the source candidate. -/
def signedRecord (c : CandidateDiagram signedSpec R) : c.data.OriginalExtraWitness :=
  ⟨c.equations, c.unitInverse, c.unitEquation⟩

/-- Theorem 8.6, recover the inverse after any GL change solely from
invariance of the conditions on the original signed diagram. -/
def signedTransfer {x : signedSpec.RawData R} (G : signedSpec.ComparisonMatrices R)
    (w : x.OriginalExtraWitness) : (x.changeChart G).OriginalExtraWitness := by
  have h : (x.changeChart G).OriginalExtraConditions :=
    ⟨fun i => (extraConditions_invariant x G i ()).1.mpr (w.equation i),
      fun j => (extraConditions_invariant x G () j).2.mpr (w.conditions.unit j)⟩
  exact h.toWitness

/-- Theorem 8.6, identify a reconstructed inverse entry by the full
coordinate comparison with the independent candidate in that frame. -/
private theorem inverse_of_readout {x : signedSpec.RawData R}
    (w : x.OriginalExtraWitness) (c : CandidateDiagram signedSpec R) (h : x = c.data) :
    w.inverse () = c.unitInverse () := by
  subst x
  exact congrArg (fun a : c.data.OriginalExtraWitness => a.inverse ())
    (PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique w (signedRecord c))

/-- Both GL paths compute the full final readout of Definition 8.5.
The direct comparison uses the product in the original forward order. -/
private theorem return_readouts (f : ℤ →ₐ[ℤ] R) :
    let a := signOver f
    let x := (positive.toCandidate.mapCoefficients f).data
    (x.changeChart a.matrices).changeChart a.symm.matrices = x ∧
      x.changeChart (a.trans a.symm).matrices = x := by
  intro a x
  have prod : (a.trans a.symm).matrices = a.symm.matrices * a.matrices :=
    funext (a.trans_matrices a.symm)
  have step : (x.changeChart a.matrices).changeChart a.symm.matrices = x := by
    have h : x.changeChart a.matrices = (negative.toCandidate.mapCoefficients f).data :=
      a.changeChart_eq
    rw [h]
    exact a.symm.changeChart_eq
  refine ⟨step, ?_⟩
  rw [prod, ← PolynomialDiagramSpec.RawData.changeChart_comp]
  exact step

/-- Theorem 8.6 on the signed diagram after arbitrary coefficient change.
The actual unit and the recovered inverse run through 1, −1, 1. The direct
whole comparison recovers the same inverse as the two successive steps. -/
theorem signedInverse_cocycle (f : ℤ →ₐ[ℤ] R) :
    let a := signOver f
    let x := (positive.toCandidate.mapCoefficients f).data
    let w := signedRecord (positive.toCandidate.mapCoefficients f)
    let y := x.changeChart a.matrices
    let t := signedTransfer a.matrices w
    aeval x.coordinates (signedSpec.unitValue ()) = 1 ∧ w.inverse () = 1 ∧
      aeval y.coordinates (signedSpec.unitValue ()) = -1 ∧ t.inverse () = -1 ∧
      aeval (y.changeChart a.symm.matrices).coordinates (signedSpec.unitValue ()) = 1 ∧
      (signedTransfer a.symm.matrices t).inverse () = 1 ∧
      (signedTransfer (a.trans a.symm).matrices w).inverse () = 1 := by
  intro a x w y t
  have source : aeval x.coordinates (signedSpec.unitValue ()) = 1 := by
    change aeval (positive.toCandidate.data.mapCoefficients f).coordinates
      (signedSpec.unitValue ()) = 1
    rw [PolynomialDiagramSpec.RawData.mapCoefficients_aeval, unitValue_changes.1, map_one]
  have target : aeval y.coordinates (signedSpec.unitValue ()) = -1 := by
    have neg := unitValue_changes.2
    rw [signComparison_changes_chart] at neg
    have hy : y = (negative.toCandidate.mapCoefficients f).data := a.changeChart_eq
    rw [hy]
    change aeval (negative.toCandidate.data.mapCoefficients f).coordinates
      (signedSpec.unitValue ()) = -1
    rw [PolynomialDiagramSpec.RawData.mapCoefficients_aeval, neg, map_neg, map_one]
  have first : (positive.toCandidate.mapCoefficients f).unitInverse () = 1 := by
    change f (positive.toCandidate.unitInverse ()) = 1
    rw [unitInverse_changes.1, map_one]
  have middle : (negative.toCandidate.mapCoefficients f).unitInverse () = -1 := by
    change f (negative.toCandidate.unitInverse ()) = -1
    rw [unitInverse_changes.2.1, map_neg, map_one]
  have step : y.changeChart a.symm.matrices = x := (return_readouts f).1
  exact ⟨source, first, target,
    (inverse_of_readout t (negative.toCandidate.mapCoefficients f) a.changeChart_eq).trans middle,
    by rw [step]; exact source,
    (inverse_of_readout (signedTransfer a.symm.matrices t)
      (positive.toCandidate.mapCoefficients f) step).trans first,
    (inverse_of_readout (signedTransfer (a.trans a.symm).matrices w)
      (positive.toCandidate.mapCoefficients f) (return_readouts f).2).trans first⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateChangingUnitExample
