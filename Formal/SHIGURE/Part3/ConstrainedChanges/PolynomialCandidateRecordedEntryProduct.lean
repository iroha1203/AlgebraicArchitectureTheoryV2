import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedIndexedFrame
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedFrameFactor

/-! # The stored matrix of a composite

## Implementation notes

On each chart of the two outer objects one may use any frame of
the middle object at the transported sort. Such a frame always
exists on that chart by applying the first comparison itself.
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

variable (z : (P D.1).shape.Vertex) (r : (D.2.1.comparisonCover E.2.1).I₀)
    (s : ((P D.1).signature z).SortType)

local notation "M" => recordedMatrixGroupoid J decl
local notation "v" => vertexOfEq (same (Sigma.fst D)) z
local notation "R" => MarkedAffineCandidate.comparisonCover
    (Sigma.fst (Sigma.snd D)) (Sigma.fst (Sigma.snd E))
local notation "p" => recordedSource J decl D E z r s

/-- The original source of Definition 8.5 is a basis even when
viewed at the common vertex on the pairwise chart. -/
theorem recordedSource_isIso : IsIso (p).2 :=
  relabelColumns_isIso ((R).f r) (independentDiagramAtShape_vertex (same D.1)
    D.2.1.evaluate.val D.2.1.evaluate.property z) ⟨s, (D.2.1.sourceFrame E.2.1 z r s).hom⟩
    (Iso.isIso_hom _)

/-- On each chart of Theorem 8.6, a middle frame for the product
exists at the translated sort. The first comparison transports it
from the original source, without any separate triviality assumption. -/
theorem recordedEntry_middle (B : Σ i, RecordedCandidate decl i)
    (f : RecordedMatrixHom J decl D B) :
    letI := M
    let V := recordedAt J decl ((R).f r) v
    let L := Marked.freeModuleSheaf ((R).X r) ((P D.1).rank z s)
    ∃ t : Points L (V.obj B), IsIso t.2 ∧
      (map L (V.map (show D ⟶ B from f)) p).1 = t.1 := by
  letI := M
  intro V L
  exact ⟨_, map_frame_isIso (asIso (V.map (show D ⟶ B from f))) p
    (recordedSource_isIso J decl D E z r s), rfl⟩

/-- In Theorem 8.6, the actual entry of the composite in the recorded
groupoid is the ordered product of the two matrices recovered in any
intermediate frame of the correct sort. No factor is assumed. -/
theorem recordedEntry_product (B : Σ i, RecordedCandidate decl i)
    (f : RecordedMatrixHom J decl D B) (g : RecordedMatrixHom J decl B E) :
    letI := M
    let V := recordedAt J decl ((R).f r) v
    let L := Marked.freeModuleSheaf ((R).X r) ((P D.1).rank z s)
    let h := (show D ⟶ B from f) ≫ (show B ⟶ E from g)
    ∀ t : Points L (V.obj B), IsIso t.2 →
      (map L (V.map (show D ⟶ B from f)) p).1 = t.1 →
      ∃ G K : Matrix.GeneralLinearGroup (Fin ((P D.1).rank z s)) Γ((R).X r, ⊤),
        map L (V.map (show D ⟶ B from f)) p = frameAction t G ∧
        map L (V.map (show B ⟶ E from g)) t = frameAction (recordedTarget J decl D E h z r s) K ∧
        recordedEntry J decl D E h z r s = K * G := by
  letI := M
  intro V L h t ht hs
  exact recordedAt_factor V (show D ⟶ B from f) (show B ⟶ E from g) p t
    (recordedTarget J decl D E h z r s) (recordedSource_isIso J decl D E z r s) ht
    (recordedTarget_isIso J decl D E h z r s) hs (recordedEntry J decl D E h z r s)
    (recordedAt_frame J decl D E h z r s)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
