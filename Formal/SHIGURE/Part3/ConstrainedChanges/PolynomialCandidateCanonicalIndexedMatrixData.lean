import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedMarkedFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedTheorySquares

/-! # The original indexed data used by the two-cover matrix comparison

## Implementation notes

Keep both original shapes and both chart covers in the types. The original
index supplies the target rank and generator equations on those shapes,
and supplies each already marked original module pair by its name.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    {i j : I} (φ : i ⟶ j)

local notation "shape" => Eq.trans (same i) (Eq.symm (same j))
local notation "ρ" => PolynomialCandidateCommonShape.quiverOfEq shape
local notation "a" => originalIndexVertexInterpretation J.theory φ
local notation "α" => originalIndexVertexTheoryIso J.theory φ

/-- The original rank equality, expressed at the literal two-cover target vertex. -/
theorem indexedComparisonRank (z : (P i).shape.Vertex) (s : ((P i).signature z).SortType) :
    (P j).rank ((ρ).obj z) ((a z).onSort s) = (P i).rank z s :=
  originalIndexVertexRank (φ := φ) (z := z) J s

/-- The original generator theory square, expressed at the literal two-cover target edge. -/
theorem indexedComparisonGenerator (e : (P i).shape.Edge) :
    Theory.ofInterpretation ((P i).interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation ((P j).interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) :=
  originalIndexGeneratorSquare J.theory φ e

variable {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL (P i) T C) (F : RawPairwiseGL (P j) T E)

/-- The typed pair of original marked module maps for each actual source name. -/
abbrev indexedComparisonPin (name : canonicalMarkedNames J T ⟨i, C, D⟩) :
    RefinedPinPair D F shape a :=
  canonicalPins J T ⟨i, C, D⟩ ⟨j, E, F⟩ φ name

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
