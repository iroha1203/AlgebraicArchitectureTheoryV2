import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexRoute

/-! # Vertex square for the recovered matrix arrow

## Implementation notes

Use the actual component of the evaluation counit for both
objects in the specified refinements.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J pulled

variable (v : S.Vertex) (X Y : Σ i, RecordedCandidate decl i)
local notation "Xf" => coefficientRecordedFamily f decl X
local notation "Yf" => coefficientRecordedFamily f decl Y
variable {Z W : Scheme.{u}} (p : W ⟶ T.left) (q : Z ⟶ W) (g : Z ⟶ U.left)
    (h : g ≫ f.left = q ≫ p)

/-- Pulling the recovered matrix arrow to the test of Theorem 8.6
gives the same vertex map as restricting the original comparison. -/
theorem coefficientTestVertexIso_natural (a : RecordedMatrixHom J decl X Y) :
    letI := G
    letI := H
    letI := N
    letI := M
    (nativePolynomialPullback g).map (recordedVertexMap J pulled v Xf Yf
      (coefficientRecordedArrow J f decl X Y a)) ≫ (routeIso (nativePolynomialPullback f.left) (nativePolynomialPullback g)
        (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h)
        (recordedLiftIso J f decl v Y Yf
        (coefficientRecordedAtIndex J f decl Y).val.hom)).hom =
      (routeIso (nativePolynomialPullback f.left) (nativePolynomialPullback g)
        (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h)
        (recordedLiftIso J f decl v X Xf
        (coefficientRecordedAtIndex J f decl X).val.hom)).hom ≫
        (nativePolynomialPullback q).map ((nativePolynomialPullback p).map (recordedVertexMap J decl v X Y a)) := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact vertexRoute_natural J f decl v X Y p q g h Xf Yf
    (recordedLiftIso J f decl v X Xf (coefficientRecordedAtIndex J f decl X).val.hom)
    (recordedLiftIso J f decl v Y Yf (coefficientRecordedAtIndex J f decl Y).val.hom)
    a (coefficientRecordedArrow J f decl X Y a) (coefficientVertexIso_natural J f decl v X Y a)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
