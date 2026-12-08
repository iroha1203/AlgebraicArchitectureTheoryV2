import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedMatrixData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedWholeMarkedHom

/-! # Original marked matrix Hom at one specified index arrow -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same) {i j : I} (φ : i ⟶ j)
    {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL (P i) T C) (F : RawPairwiseGL (P j) T E)

local notation "shape" => Eq.trans (same i) (Eq.symm (same j))
local notation "a" => originalIndexVertexInterpretation J.theory φ
local notation "α" => originalIndexVertexTheoryIso J.theory φ
local notation "ha" => originalIndexVertexInterpretation_arrow J.theory φ

/-- Evaluate all full GLs over one actual original index arrow, keeping
its original marks on the two independently chosen object covers. -/
def canonicalIndexedMatrixPinEquiv :=
  refinedWholeMarkedHomEquiv (P := P i) (Q := P j) (T := T) (C := C) (E := E)
    D F shape a α ha (indexedComparisonGenerator J φ) (indexedComparisonRank J φ)
    (Names := canonicalMarkedNames J T ⟨i, C, D⟩) (indexedComparisonPin J φ D F)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
