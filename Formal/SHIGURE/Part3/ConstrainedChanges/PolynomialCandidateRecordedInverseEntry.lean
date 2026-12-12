import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartEntryAlgebra
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseOfEntries
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedEntry

/-! # Transport of the stored inverse coordinates

## Implementation notes

Both inverse fields are indexed by the given unit name. Use the
specific leg chosen during re-extraction, including the equality
of its two structural maps to the coefficient scheme.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T U : Over (Spec (.of k))}
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    (i : I) (X : RecordedCandidate decl i)

local notation "C" => Sigma.fst X

/-- Read a unit inverse in the coefficient algebra given by its
actual affine chart in Definition 8.5. -/
def recordedInverse (r : (C).U.I₀) (l : (P i).UnitName) : (C).U.X r :=
  letI : Algebra k ((C).U.X r) := (extraTestScalarMap (T := T) ((C).U.f r)).toAlgebra
  (X.2 r).val.inverse l

/-- The inverse variable in the new record of Theorem 8.6 is
the image of the old variable under the very same chart map as
the ordinary coordinates of Definition 8.5. -/
theorem coefficientRecordedObject_inverse (j : (actualAffineTestCover (C).U f.left).I₀)
    (l : (P i).UnitName) :
    recordedInverse (fun a => (decl a).pullback f) i (coefficientRecordedObject f decl i X) j l =
      chartEntryMap (actualAffineTestCover_chartMap (C).U f.left j)
        (recordedInverse decl i X (actualAffineTestCover_chartIndex (C).U f.left j) l) := by
  let m := actualAffineTestCover_chartIndex (C).U f.left j
  let g := actualAffineTestCover_chartMap (C).U f.left j
  let V := actualAffineTestCover (C).U f.left
  letI : Algebra k ((C).U.X m) := (extraTestScalarMap (T := T) ((C).U.f m)).toAlgebra
  letI : Algebra k (V.X j) := (extraTestScalarMap (T := U) (V.f j)).toAlgebra
  let φ := chartEntryAlgHom f ((C).U.f m) (V.f j) g (actualAffineTestCover_chartMap_comp (C).U f.left j)
  exact @PolynomialDiagramSpec.RawData.OriginalExtraWitness.inverse_of_entries k ((C).U.X m) (V.X j) _ _ _ _ _ (P i)
    ((C).D.core m).data ((coefficientRecordedObject f decl i X).1.D.core j).data
    φ (coefficientRecordedObject_entry f decl i X j) (X.2 m).val
    ((coefficientRecordedObject f decl i X).2 j).val l

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
