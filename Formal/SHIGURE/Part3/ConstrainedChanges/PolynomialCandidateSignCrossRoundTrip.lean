import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSignCrossAdmission
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompareIndexedInverses

/-! # Inverse recovery across the two distinct indices

## Implementation notes

Apply the cocycle to the comparison and its inverse. The
input is the full family on the two-chart integer diagram,
not an abstract choice of a common scalar.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open IndependentMarkedDiagram PolynomialCandidateIndexedExecution PolynomialSupportedTerminals
open PolynomialIndexedMixedIndex

/-- Use the two connected indices of Definition 8.5 to
compose the change of index with its inverse. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid

local notation "J" => constantOriginalDiagramIndex twoSignSpec Bool
local notation "G" => independentLawfulGroupoid J integral
local notation "d" => (fun _ : Bool => twoSignDeclaration false)

/-- Theorem 8.6. Taking the actual inverse comparison back
to the first index restores the entire family of test records. -/
theorem signCrossIndex_roundTrip :
    letI := G
    let t : twoSignDiagram.FixedAtlas (twoSignDeclaration false) :=
      ⟨AtlasExample.charts, fun r => ⟨twoSignCharts r, (twoSignValid r).1⟩⟩
    let w := twoSignDiagram.recoveredInverses (twoSignDeclaration false)
      (twoSignInvariant false) twoSign_admits
    compareIndexedInverses J d signCrossIndex_invariant (inv signCrossIndex) t
      (compareIndexedInverses J d signCrossIndex_invariant signCrossIndex t w) = w := by
  letI := G
  intro t w
  rw [compareIndexedInverses_comp, IsIso.hom_inv_id]
  exact compareIndexedInverses_id J d signCrossIndex_invariant (signIndexedObject false) t w

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
