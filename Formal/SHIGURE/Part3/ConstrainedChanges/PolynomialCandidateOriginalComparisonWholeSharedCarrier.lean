import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierFrameReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholePin

/-! # Original shared carrier pins and identity components of the same recovered GL -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies
open PolynomialCandidateComparisonFrames

/-- Read a frame in its own coordinates to test shared frame preservation by identity in Proposition
7.9. -/
private theorem matrixOfFrame {X : Scheme.{u}} {m : ℕ} {A : X.Modules}
    (f : Marked.freeModuleSheaf X m ≅ A) :
    freeChartLinearMapMatrixEquiv (Iso.refl _) f f.hom = 1 := by
  rw [freeChartLinearMapMatrixEquiv_apply]
  simp only [Iso.refl_hom, Iso.hom_inv_id]
  exact freeSheafLinearMapMatrix_id X m

/-- Chart reading commutes with the prescribed rank cast of the frame
constructed on an original identity carrier. -/
theorem originalChartPin_identityFrame_rank {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (identity : D.OriginalCarrierOverlapOne z s) {m : ℕ} (rank : P.rank z s = m) (r : cover.I₀) :
    D.originalChartPin r z s (rankFrame rank (D.originalIdentityCarrierFrame z s identity)).hom =
      (rankFrame rank (D.frame r z s)).hom := by
  cases rank
  simpa only [rankFrame, eqToIso_refl, Iso.refl_trans] using D.originalIdentityCarrierFrame_recovers z s identity r

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (shape : P.shape = Q.shape)

/-- Match the target vertex by shape equality to test the interpreted shared sort of Definition 8.5.
-/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))

/-- Fix the comparison type over the given theory isomorphisms for the shared carrier identity test
in Theorem 8.6. -/
private abbrev wholeChartComparison :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram E.localDiagram (comparisonQuiver shape)
    D.originalPointLocalLaws E.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape shape E.localDiagram E.originalPointLocalLaws) α

variable (W : wholeChartComparison D E shape α)
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

variable (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (sourceOne : D.OriginalCarrierOverlapOne z s)
    (targetOne : E.OriginalCarrierOverlapOne ((comparisonQuiver shape).obj z) ((a z).onSort s))

include q in
/-- The whole comparison fixes the generated shared carrier precisely
when its original recovered chart GL has identity at that carrier.
The frames are generated from the original overlap data of each object. -/
theorem originalWholeIdentityCarrier_iff_GL_one :
    (D.originalIdentityCarrierFrame z s sourceOne).hom ≫
        ((D.originalWholeEndpoint E shape a α ha W z).onSort s).hom =
      (rankFrame (ranks z s) (E.originalIdentityCarrierFrame ((comparisonQuiver shape).obj z)
        ((a z).onSort s) targetOne)).hom ↔
      ∀ r : cover.I₀, (D.originalWholeChartGL E shape a α ha W ranks z r).matrices s = 1 := by
  let w := (comparisonQuiver shape).obj z
  let t := (a z).onSort s
  let p := (D.originalIdentityCarrierFrame z s sourceOne).hom
  let f := E.originalIdentityCarrierFrame w t targetOne
  refine (D.originalWholeChartPin_iff_matrix E shape a α ha q W ranks z s p (rankFrame (ranks z s) f).hom).trans ?_
  apply forall_congr'
  intro r
  have src : D.originalChartPin r z s p = (D.frame r z s).hom :=
    D.originalIdentityCarrierFrame_recovers z s sourceOne r
  have dst : E.originalChartPin r w t (rankFrame (ranks z s) f).hom =
      (rankFrame (ranks z s) (E.frame r w t)).hom :=
    E.originalChartPin_identityFrame_rank w t targetOne (ranks z s) r
  rw [src, dst]
  simp only [matrixOfFrame, Matrix.mul_one]
  let G := (D.originalWholeChartGL E shape a α ha W ranks z r).matrices s
  let frame := rankFrame (ranks z s) (E.frame r w t)
  have target : freeChartLinearMapMatrixEquiv (Iso.refl _) frame frame.hom = 1 := matrixOfFrame frame
  change G.val = freeChartLinearMapMatrixEquiv (Iso.refl _) frame frame.hom ↔ G = 1
  constructor
  · intro h
    exact Units.ext (h.trans target)
  · intro h
    have val : G.val = 1 := congrArg Units.val h
    exact val.trans target.symm

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
