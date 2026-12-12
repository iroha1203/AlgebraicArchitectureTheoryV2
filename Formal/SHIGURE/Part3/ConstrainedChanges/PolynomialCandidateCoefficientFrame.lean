import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientTestVertexIso
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompareFrameEquation

/-! # Pulling labelled frames to the new atlas

## Implementation notes

Use the actual vertex comparison, including the free source
isomorphism in the pullback of each labelled frame.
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

open PolynomialCandidateNativePins

variable {n : ℕ}

/-- The chart frame of Theorem 8.6 over the changed coefficients
uses the comparison from the re-extracted atlas to the old one. -/
def coefficientFrame :
    Points (Marked.freeModuleSheaf W n) ((nativePolynomialPullback p).obj (recordedVertex (same := same) decl v X)) →
      Points (Marked.freeModuleSheaf Z n) ((nativePolynomialPullback g).obj (recordedVertex (same := same) pulled v Xf)) := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact fun t => map (Marked.freeModuleSheaf Z n)
    (routeIso (nativePolynomialPullback f.left) (nativePolynomialPullback g)
        (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h)
        (recordedLiftIso J f decl v X Xf (coefficientRecordedAtIndex J f decl X).val.hom)).inv (pullbackPoint q n t)

/-- The transported columns of Definition 8.5 form an actual basis
whenever the original columns do. No flatness is used. -/
theorem coefficientFrame_isIso :
    ∀ t : Points (Marked.freeModuleSheaf W n) ((nativePolynomialPullback p).obj (recordedVertex (same := same) decl v X)),
      IsIso t.2 → IsIso (coefficientFrame J f decl v X p q g h t).2 := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro t ht
  exact map_frame_isIso (routeIso (nativePolynomialPullback f.left) (nativePolynomialPullback g)
        (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h)
        (recordedLiftIso J f decl v X Xf (coefficientRecordedAtIndex J f decl X).val.hom)).symm
    (pullbackPoint q n t) (pullbackPoint_isIso q t ht)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
