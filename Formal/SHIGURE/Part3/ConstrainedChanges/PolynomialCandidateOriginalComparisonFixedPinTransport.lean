import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholePin

/-! # The two actual fixed pin maps along an original name correspondence -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (b : P.FixedBlock) (s : (P.fixedSignature b).SortType)

attribute [local instance] fixedRelEmpty fixedPartialEmpty

/-- The actual original fixed chart mark on every original fixed source vector. -/
def originalLocalFixedComparisonPin (r : cover.I₀) :
    Marked.freeModuleSheaf (cover.X r) (P.fixedRank b s) ⟶
      (D.model r (P.fixedVertex b)).str.carrier ((P.fixedNames b).val.onSort s) :=
  (pullFreeFrame (cover.f r) (originalFixedFrame (P := P) (T := T) b s)).hom ≫
    ((D.fixedMark b r).onSort s).hom

/-- The whole-comparison pin reader gives exactly the original local mark. -/
theorem originalChartPin_fixed (r : cover.I₀) :
    D.originalChartPin r (P.fixedVertex b) ((P.fixedNames b).val.onSort s)
        (D.originalFixedComparisonPin b s) = D.originalLocalFixedComparisonPin b s r :=
  D.originalFixedComparisonPin_recovers b s r

variable {w : P.shape.Vertex} {t : (P.signature w).SortType} {l : ℕ}
    (atVertex : P.fixedVertex b = w)
    (atSort : cast (congrArg (fun z => (P.signature z).SortType) atVertex)
      ((P.fixedNames b).val.onSort s) = t)

include atVertex atSort in
/-- A named fixed block uses the rank agreement already prescribed for
its compared vertex and sort. -/
theorem fixedPinRankOfVertex (rank : P.rank w t = l) : P.fixedRank b s = l := by
  cases atVertex
  cases atSort
  exact (P.fixedRanks b s).symm.trans rank

variable (atRank : P.fixedRank b s = l)

/-- The target fixed mark, read at its prescribed comparison vertex, sort and rank. -/
def originalFixedPinAt :
    Marked.freeModuleSheaf T.left l ⟶ (D.globalModel w).str.carrier t := by
  cases atVertex
  cases atSort
  cases atRank
  exact D.originalFixedComparisonPin b s

/-- The same original target fixed mark with its prescribed transports on a chart. -/
def originalLocalFixedPinAt (r : cover.I₀) :
    Marked.freeModuleSheaf (cover.X r) l ⟶ (D.model r w).str.carrier t := by
  cases atVertex
  cases atSort
  cases atRank
  exact D.originalLocalFixedComparisonPin b s r

/-- The original counit retains the literal target fixed mark and all its
original vertex, sort and rank transports. -/
theorem originalChartPin_fixedAt (r : cover.I₀) :
    D.originalChartPin r w t (D.originalFixedPinAt b s atVertex atSort atRank) =
      D.originalLocalFixedPinAt b s atVertex atSort atRank r := by
  cases atVertex
  cases atSort
  cases atRank
  exact D.originalChartPin_fixed b s r

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
