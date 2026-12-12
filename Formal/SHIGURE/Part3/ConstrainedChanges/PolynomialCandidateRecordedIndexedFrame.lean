import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedVertexTest
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRelabelColumns
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedWholeFrame

/-! # The actual matrices of the indexed vertex test

## Implementation notes

The two vertex equalities come from transport along the shape.
The whole comparison on the common shape is the image of the
same GL family, with the original index arrow.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    (D E : Σ i, RecordedCandidate decl i)

open PolynomialCandidateNativePins

local notation "M" => recordedMatrixGroupoid J decl
local notation "A" => (Sigma.fst (Sigma.snd D))
local notation "B" => (Sigma.fst (Sigma.snd E))
local notation "ρ" => PolynomialCandidateCommonShape.quiverOfEq (Eq.trans (same (Sigma.fst D)) (Eq.symm (same (Sigma.fst E))))

variable (f : RecordedMatrixHom J decl D E)
    (z : (P D.1).shape.Vertex) (r : (D.2.1.comparisonCover E.2.1).I₀)
    (s : ((P D.1).signature z).SortType)

local notation "a" => originalIndexVertexInterpretation J.theory (Sigma.fst f)
local notation "ranks" => indexedComparisonRank J (Sigma.fst f)
local notation "R" => MarkedAffineCandidate.comparisonCover A B
local notation "v" => vertexOfEq (same (Sigma.fst D)) z
local notation "src" => independentDiagramAtShape_vertex (same (Sigma.fst D))
    (Subtype.val (MarkedAffineCandidate.evaluate A)) (Subtype.property (MarkedAffineCandidate.evaluate A)) z
local notation "dst" => independentTargetVertex (alignment := same) (i := (Sigma.fst D)) (j := (Sigma.fst E))
    (Subtype.val (MarkedAffineCandidate.evaluate B)) (Subtype.property (MarkedAffineCandidate.evaluate B)) z

/-- The source frame of Theorem 8.6 on the actual pairwise chart. -/
def recordedSource :
    letI := M
    Points (Marked.freeModuleSheaf ((R).X r) ((P D.1).rank z s)) ((recordedAt J decl ((R).f r) v).obj D) :=
  relabelColumns ((R).f r) src ⟨s, ((A).sourceFrame B z r s).hom⟩

/-- The translated target frame of Definition 8.5, including its
rank identification and its original sort label. -/
def recordedTarget :
    letI := M
    Points (Marked.freeModuleSheaf ((R).X r) ((P D.1).rank z s)) ((recordedAt J decl ((R).f r) v).obj E) :=
  relabelColumns ((R).f r) dst ⟨(a z).onSort s, ((A).targetFrame B ρ a ranks z r s).hom⟩

/-- The original target frame gives a faithful GL test for Theorem 8.6. -/
theorem recordedTarget_isIso : IsIso (recordedTarget J decl D E f z r s).2 :=
  relabelColumns_isIso ((R).f r) dst ⟨(a z).onSort s, ((A).targetFrame B ρ a ranks z r s).hom⟩
    (Iso.isIso_hom _)

/-- The matrix of Theorem 8.6 is read directly from the stored
family on the given common chart, before evaluating the comparison. -/
abbrev recordedEntry := (((f.2.val.val z).val r).matrices s)

/-- The actual action of Theorem 8.6 on the labelled source frame
is exactly its recorded GL in the labelled target frame. -/
theorem recordedAt_frame :
    letI := M
    map (Marked.freeModuleSheaf ((R).X r) ((P D.1).rank z s))
      ((recordedAt J decl ((R).f r) v).map (show D ⟶ E from f)) (recordedSource J decl D E z r s) =
      frameAction (recordedTarget J decl D E f z r s) (recordedEntry J decl D E f z r s) := by
  let W := (recordedMatrixFiberEquiv J decl D E f.1 f.2).val
  let h := independentIndexedTargetRelations (alignment := same) (i := D.1) (j := E.1)
    (B).evaluate.val (B).evaluate.property
  have vertex := independentWholeAtIndexEquiv_app J.theory f.1 (A).evaluate.val (B).evaluate.val
    (A).evaluate.property (B).evaluate.property W z
  have act := (A).wholeComparison_frameAction B ρ h a (originalIndexVertexTheoryIso J.theory f.1)
    (originalIndexVertexInterpretation_arrow J.theory f.1) (indexedComparisonGenerator J f.1)
    ranks f.2.val z r s
  exact relabelColumns_action ((R).f r) src dst _ _ vertex _ _ _ act

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
