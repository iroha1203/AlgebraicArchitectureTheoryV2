import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusChangeFamily

/-! # Reading back the actual edge of a lawful record

## Implementation notes

Compare the components as functors. This keeps all the
comparisons even for a nonfaithful translation action.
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

/-- Construction 8.8. Use the original types on both sides of
the coefficient comparison to keep the whole record observable. -/
def readLocusChange (edge : S.Edge) {T : Over (Spec (.of k))}
    (decl : ∀ i, OriginalExtraCoordinates (P i) T) :
    letI := independentLawfulGroupoid J T
    (markedAtlasLocus J decl).FullSubcategory ⥤
      ChangeGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left)) :=
  (locusChangeFamily J edge).app ((coefficientDeclarations P).elementsMk (op T) decl)

/-- Construction 8.8. At each test the coherent reading has
exactly the original arrow and its original comparison squares. -/
theorem locusChangeFamily_app (edge : S.Edge) {T : Over (Spec (.of k))}
    (decl : ∀ i, OriginalExtraCoordinates (P i) T) :
    letI := independentLawfulGroupoid J T
    readLocusChange J edge decl =
      gatedIndependentIndexedEdge J T (markedAtlasLocus J decl) edge := by
  letI := independentLawfulGroupoid J T
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
