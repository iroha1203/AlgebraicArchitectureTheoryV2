import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapAffineFreeSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapFramedEdgeViaAffine
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointLocalData

/-! # Original mixed maps commute with the actual geometric overlap maps -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- Each actual original mixed H commutes with the original GL overlap
maps at its own source and interpreted target sorts. -/
theorem geometricOverlapEdge_square (r l : cover.I₀) (e : P.shape.Edge)
    (s : (P.signature e.1).SortType) :
    (Scheme.Modules.pullback (pullback.fst (cover.f r) (cover.f l))).map ((D.edge e r).onSort s) ≫
        (D.overlap r l e.2.1).hom.onSort ((P.interpretation e).onSort s) =
      (D.overlap r l e.1).hom.onSort s ≫
        (Scheme.Modules.pullback (pullback.snd (cover.f r) (cover.f l))).map ((D.edge e l).onSort s) := by
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover l)
  letI : Algebra k Γ(cover.X l, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover l)
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f l), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  let left := pullback.fst (cover.f r) (cover.f l)
  let right := pullback.snd (cover.f r) (cover.f l)
  let p := pairLeft T cover r l ≫ affineTest (PolynomialEvaluationChart.coverTest T cover r)
  let q := pairRight T cover r l ≫ affineTest (PolynomialEvaluationChart.coverTest T cover l)
  let f := SHIGURE.specOverPointEquiv (pairTest T cover r l) Γ(cover.X r, ⊤) p
  let g := SHIGURE.specOverPointEquiv (pairTest T cover r l) Γ(cover.X l, ⊤) q
  let t := (P.interpretation e).onSort s
  have src := framedEdgeViaAffine P (D.point r) f (cover.X r).toSpecΓ left
    (originalAffineFactor p.left) e s
  have dst := framedEdgeViaAffine P (D.point l) g (cover.X l).toSpecΓ right
    (originalAffineFactor q.left) e s
  have framed := affineOverlapFreeSquare P (D.point r) (D.point l) f g (D.comparison r l) e s
  rw [← src, ← dst] at framed
  apply (rawFrameSquare_iff
    (canonicalPulledFrame (P.rank e.1) (D.model r e.1).str.carrier (D.frame r e.1) left s)
    (canonicalPulledFrame (P.rank e.2.1) (D.model r e.2.1).str.carrier (D.frame r e.2.1) left t)
    (canonicalPulledFrame (P.rank e.1) (D.model l e.1).str.carrier (D.frame l e.1) right s)
    (canonicalPulledFrame (P.rank e.2.1) (D.model l e.2.1).str.carrier (D.frame l e.2.1) right t)
    ((Scheme.Modules.pullback left).map ((D.edge e r).onSort s))
    ((Scheme.Modules.pullback right).map ((D.edge e l).onSort s))
    ((D.overlap r l e.1).hom.onSort s) ((D.overlap r l e.2.1).hom.onSort t)).2
  rw [D.overlap_onSort r l e.1 s, D.overlap_onSort r l e.2.1 t]
  dsimp only [left, right, t] at framed ⊢
  simpa only [SheafPolynomialChange.pullback_onSort, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.id_comp, Category.comp_id] using framed

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
