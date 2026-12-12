import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientTestVertexIso
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompareFrameEquation

/-! # Frame equations for the recovered arrow

## Implementation notes

Use naturality on the test before reading the resulting arrow
in the two transported frames.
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

/-- On any compatible test of Theorem 8.6 the re-extracted arrow
has the image matrix in the transported frames. -/
theorem coefficientFrame_action (a : RecordedMatrixHom J decl X Y) {n : ℕ} :
    letI := G
    letI := H
    letI := M
    letI := N
    let L := Marked.freeModuleSheaf W n
    let K := Marked.freeModuleSheaf Z n
    let b := coefficientRecordedArrow J f decl X Y a
    ∀ (t : Points L ((nativePolynomialPullback p).obj (recordedVertex (same := same) decl v X)))
      (u : Points L ((nativePolynomialPullback p).obj (recordedVertex (same := same) decl v Y)))
      (A : Matrix.GeneralLinearGroup (Fin n) Γ(W, ⊤)),
    map L ((nativePolynomialPullback p).map (recordedVertexMap J decl v X Y a)) t = frameAction u A →
    map K ((nativePolynomialPullback g).map (recordedVertexMap J pulled v Xf Yf b))
        (map K (routeIso (nativePolynomialPullback f.left) (nativePolynomialPullback g)
        (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h)
        (recordedLiftIso J f decl v X Xf (coefficientRecordedAtIndex J f decl X).val.hom)).inv (pullbackPoint q n t)) =
      frameAction
        (map K (routeIso (nativePolynomialPullback f.left) (nativePolynomialPullback g)
        (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h)
        (recordedLiftIso J f decl v Y Yf (coefficientRecordedAtIndex J f decl Y).val.hom)).inv (pullbackPoint q n u))
        (Matrix.GeneralLinearGroup.map q.appTop.hom A) := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro L K b t u A eqn
  exact compare_frameEquation q ((nativePolynomialPullback g).map (recordedVertexMap J pulled v Xf Yf b))
    ((nativePolynomialPullback p).map (recordedVertexMap J decl v X Y a))
    (routeIso (nativePolynomialPullback f.left) (nativePolynomialPullback g)
        (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h)
        (recordedLiftIso J f decl v X Xf (coefficientRecordedAtIndex J f decl X).val.hom))
    (routeIso (nativePolynomialPullback f.left) (nativePolynomialPullback g)
        (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h)
        (recordedLiftIso J f decl v Y Yf (coefficientRecordedAtIndex J f decl Y).val.hom))
    (coefficientTestVertexIso_natural J f decl v X Y p q g h a) t u A eqn

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
