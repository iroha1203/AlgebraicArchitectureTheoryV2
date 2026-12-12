import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignInverseFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSignCrossIndex

/-! # Independent admission at the two translation indices

## Implementation notes

The positive prescription is the same at the two ends.
Changing just the second prescription breaks preservation,
even though a whole comparison of the diagrams exists.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open IndependentMarkedDiagram PolynomialCandidateIndexedExecution PolynomialSupportedTerminals
open PolynomialIndexedMixedIndex

/-- Use the two connected indices of Definition 8.5 to
test the local conditions across a change of index. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid

local notation "J" => constantOriginalDiagramIndex twoSignSpec Bool
local notation "G" => independentLawfulGroupoid J integral
local notation "d" => (fun _ : Bool => twoSignDeclaration false)

/-- The positive section satisfies the comparison hypothesis of
Definition 8.5 for every original diagram over the integral base. -/
theorem signCrossIndex_invariant : PreservesExtraTests J d :=
  fun {_ Y} _ _ _ _ _ b _ hb _ => positiveExtra_onDiagram Y.2.val b hb

/-- Switching the prescription with the index violates the
hypothesis of Definition 8.5 on the original marked comparison. -/
theorem signCrossIndex_not_invariant : ¬ PreservesExtraTests J twoSignDeclaration := by
  letI := G
  intro h
  have t := twoSignDiagram.compareInverseFamily twoSignDiagram
    (twoSignDeclaration false) (twoSignDeclaration true) (h signCrossIndex) twoSign_admits
  exact twoSign_inverseFamily.2 ⟨t⟩

/-- Theorem 8.6. Preserving the fixed entry gives the same
admission decision at both ends of the given comparison. -/
theorem signCrossIndex_preserves :
    markedAtlasLocus J d (signIndexedObject false) ↔
      markedAtlasLocus J d (signIndexedObject true) := by
  letI := G
  obtain ⟨t⟩ := twoSignDiagram.fixedAtlas_of_admission _ twoSign_admits
  exact markedAtlasLocus_compare J d signCrossIndex_invariant signCrossIndex t t

/-- Theorem 8.6. The comparison exists before imposing the
coordinate prescriptions. It cannot carry admission across the
opposite signs, by the original obstruction on D(3). -/
theorem signCrossIndex_changed :
    letI := G
    Nonempty (signIndexedObject false ⟶ signIndexedObject true) ∧
      markedAtlasLocus J twoSignDeclaration (signIndexedObject false) ∧
      ¬ markedAtlasLocus J twoSignDeclaration (signIndexedObject true) :=
  letI := G
  ⟨⟨signCrossIndex⟩, twoSign_admits, twoSign_rejects⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
