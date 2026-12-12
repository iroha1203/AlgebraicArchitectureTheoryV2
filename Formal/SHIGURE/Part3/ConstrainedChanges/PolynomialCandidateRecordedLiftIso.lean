import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedLocusVertexSquare

/-! # Vertex transport between two recorded atlases

## Implementation notes

Use arbitrary re-extracted atlases and comparisons first. This
keeps the argument independent of the chosen affine refinement.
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
local notation "E" => recordedMatrixLocusEquivalence J decl
local notation "F" => recordedMatrixLocusEquivalence J pulled

variable (v : S.Vertex) (X Y : Σ i, RecordedCandidate decl i)

/-- The comparison of Definition 8.5 at a vertex, followed by
the inverse identification with the actual pulled model. -/
def recordedLiftIso (R : Σ i, RecordedCandidate pulled i) :
    letI := G
    letI := H
    letI := M
    letI := N
    ((F).functor.obj R ⟶ (coefficientLocus J f decl).obj ((E).functor.obj X)) →
      (recordedVertex (same := same) pulled v R ≅
        (nativePolynomialPullback f.left).obj (recordedVertex (same := same) decl v X)) := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s
  let w := (Quotient.functor S.NamedRelation).obj v
  let d := independentPulledExecutionIso (same X.1) f X.2.1.evaluate.val X.2.1.evaluate.property
  exact s.hom.val.whole.app w ≪≫ (d.app w).symm

/-- An identified lift of a recorded arrow in Theorem 8.6
retains the actual vertex square on every presentation. -/
theorem recordedLiftIso_square (R Q : Σ i, RecordedCandidate pulled i)
    (a : RecordedMatrixHom J decl X Y) (b : RecordedMatrixHom J pulled R Q) :
    letI := G
    letI := H
    letI := M
    letI := N
    ∀ (s : (F).functor.obj R ⟶ (coefficientLocus J f decl).obj ((E).functor.obj X))
      (t : (F).functor.obj Q ⟶ (coefficientLocus J f decl).obj ((E).functor.obj Y)),
    (F).functor.map (show R ⟶ Q from b) ≫ t =
      s ≫ (coefficientLocus J f decl).map ((E).functor.map (show X ⟶ Y from a)) →
    recordedVertexMap J pulled v R Q b ≫ (recordedLiftIso J f decl v Y Q t).hom =
      (recordedLiftIso J f decl v X R s).hom ≫
      (nativePolynomialPullback f.left).map (recordedVertexMap J decl v X Y a) := by
  letI := G
  letI := H
  letI := M
  letI := N
  intro s t sq
  exact markedLocusVertex_square J f decl v ((E).functor.map (show X ⟶ Y from a))
    ((F).functor.map (show R ⟶ Q from b)) s t sq

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
