import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalChangeFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientLocusFamily

/-! # Reading changes on the full admitted family

## Implementation notes

Pull back the same comparison along the declaration projection.
Only the diagram admitted by the original local tests is used
in the resulting change family.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same)

open Opposite

local notation "base" => CategoryOfElements.π (coefficientDeclarations P)

/-- Construction 8.8. Models over the coefficient base carrying
the prescribed values of Definition 8.5. -/
def declaredModelFamily (P : I → PolynomialDiagramSpec k) :=
  (CategoryOfElements.π (coefficientDeclarations P)).toPseudoFunctor.comp (groundModelFamily k)

/-- Construction 8.8. Reading the selected change is pseudonatural
on the actual independent locus of Theorem 8.6. -/
def locusChangeFamily (edge : S.Edge) :
    FamilyComparison (coefficientLocusFamily J) (changeFamily (declaredModelFamily P)) :=
  letI := coefficientAdmission_closed J
  let inc := FamilyComparison.ofStrong (coefficientAdmission J).ι
  let read := FamilyComparison.baseReindex base (originalChangeFamily J edge)
  inc.comp (read.comp (reindexChanges (groundModelFamily k) base))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
