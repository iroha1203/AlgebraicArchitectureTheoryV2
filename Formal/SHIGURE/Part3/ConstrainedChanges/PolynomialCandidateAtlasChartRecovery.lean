import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAtlasInverse
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedInverseEntry

/-! # Inverse descent on a recorded candidate

## Implementation notes

Identify the inverse forced by the semantic criterion on any
restriction of the chart with the prescribed array entry.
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

local notation "adm" => MarkedAffineCandidate.evaluate_admits C (decl i) (Sigma.snd X)
local notation "allow" => MarkedAffineCandidate.recordedTests_valid C (decl i) (Sigma.snd X)

/-- Theorem 8.6. The independent record reconstructed from admission
on the evaluation test returns the stored inverse of Definition 8.5. -/
theorem atlasInverseRecord_entry (inv : (A).OriginalAllowedExtrasInvariant (decl i))
    (r : (C).U.I₀) (j : (P i).UnitName) :
    (A).atlasInverse (decl i) inv adm (allow r).1 j = recordedInverse decl i X r j := by
  letI : Algebra k ((C).U.X r) := (extraTestScalarMap (T := T) ((C).U.f r)).toAlgebra
  exact (A).atlasInverse_of_data (decl i) inv adm (allow r).1
    ((C).D.core r).data ((C).recordedTests_data r) j (X.2 r).val

/-- Theorem 8.6. On an arbitrary affine leg into a chosen chart,
the inverse given by the independent test is still the image of
the actual scalar of Definition 8.5. -/
theorem atlasInverseRecord_leg (inv : (A).OriginalAllowedExtrasInvariant (decl i))
    (r : (C).U.I₀) {S : Type u} [CommRing S]
    (g : Spec (.of S) ⟶ Spec ((C).U.X r)) (j : (P i).UnitName) :
    (A).atlasInverse (decl i) inv adm
        ((A).pulledOriginalTest_allowed (decl i) ((C).recordedTests r) g (allow r).1) j =
      chartEntryMap g (recordedInverse decl i X r j) := by
  letI : Algebra k ((C).U.X r) := (extraTestScalarMap (T := T) ((C).U.f r)).toAlgebra
  letI : Algebra k S := (extraTestScalarMap (T := T) (g ≫ (C).U.f r)).toAlgebra
  exact ((A).atlasInverse_pullback (decl i) inv adm (allow r).1 g j).trans
    (congrArg (chartEntryMap g) (atlasInverseRecord_entry decl i X inv r j))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
