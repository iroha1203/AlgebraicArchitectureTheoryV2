import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInverse
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedInverseEntry

/-! # All inverse witnesses on actual candidate charts

## Implementation notes

On the given chart the counit determines the original entries.
Thus no invariance premise is required to read the inverse there
or on any affine leg into it.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (decl : ∀ i, OriginalExtraCoordinates (P i) T) (i : I) (X : RecordedCandidate decl i)
local notation "C" => Sigma.fst X
local notation "A" => Subtype.val (MarkedAffineCandidate.evaluate C)

/-- Theorem 8.6. Every witness on a chart of the evaluated diagram
has the stored inverse of Definition 8.5, including the one
reconstructed from an independently chosen valid atlas. -/
theorem recordedTest_inverse (r : (C).U.I₀) (j : (P i).UnitName) :
    letI : Algebra k ((C).U.X r) := (extraTestScalarMap (T := T) ((C).U.f r)).toAlgebra
    ∀ w : OriginalAffineTest.ExtraWitness A ((C).recordedTests r),
      w.inverse j = recordedInverse decl i X r j := by
  letI : Algebra k ((C).U.X r) := (extraTestScalarMap (T := T) ((C).U.f r)).toAlgebra
  intro w
  exact @PolynomialDiagramSpec.RawData.OriginalExtraWitness.inverse_of_entries
    k ((C).U.X r) ((C).U.X r) _ _ _ _ _ (P i) ((C).D.core r).data
    (OriginalAffineTest.readout A ((C).recordedTests r)) (AlgHom.id k _)
    (fun l => congrArg (fun d : (P i).RawData ((C).U.X r) => d.coordinates l)
      ((C).recordedTests_data r)) (X.2 r).val w j

/-- Theorem 8.6. For any affine leg into a chosen chart, the
inverse of the pulled test is the image of the original record. -/
theorem recordedTest_inverse_leg (r : (C).U.I₀) {S : Type u} [CommRing S]
    (g : Spec (.of S) ⟶ Spec ((C).U.X r)) (j : (P i).UnitName) :
    letI : Algebra k S := (extraTestScalarMap (T := T) (g ≫ (C).U.f r)).toAlgebra
    ∀ w : OriginalAffineTest.ExtraWitness A ((A).pulledOriginalTest ((C).recordedTests r) g),
      w.inverse j = chartEntryMap g (recordedInverse decl i X r j) := by
  letI : Algebra k ((C).U.X r) := (extraTestScalarMap (T := T) ((C).U.f r)).toAlgebra
  letI : Algebra k S := (extraTestScalarMap (T := T) (g ≫ (C).U.f r)).toAlgebra
  let φ := chartEntryAlgHom (𝟙 T) ((C).U.f r) (g ≫ (C).U.f r) g (Category.comp_id _).symm
  intro w
  exact @PolynomialDiagramSpec.RawData.OriginalExtraWitness.inverse_of_entries
    k ((C).U.X r) S _ _ _ _ _ (P i) ((C).D.core r).data
    (OriginalAffineTest.readout A ((A).pulledOriginalTest ((C).recordedTests r) g)) φ
    (fun l => by rw [← (C).recordedTests_data r]; exact (A).pulledOriginalTest_entry _ g l)
    (X.2 r).val w j

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
