import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonVertexReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonTestCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonGeometricCarrier

/-! # The original cross-chart comparison on the actual double overlaps -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal
open PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (z : P.shape.Vertex) (w : Q.shape.Vertex)
    (a : Interpretation (P.theory z) (Q.theory w))
    (ranks : ∀ s, Q.rank w (a.onSort s) = P.rank z s)
    (G : ∀ r : cover.I₀, ChartVertexGL D E r z w a ranks)

/-- Pull the first chart matrix to the double overlap for the descent morphism equation of
Proposition 7.9. -/
private abbrev firstProjection (r l : cover.I₀) := pullback.fst (cover.f r) (cover.f l)
/-- Pull the second chart matrix to the same overlap for comparison after the source transition in
Proposition 7.9. -/
private abbrev secondProjection (r l : cover.I₀) := pullback.snd (cover.f r) (cover.f l)

/-- The original descent morphism condition on the four raw matrices on an
actual double overlap. The target component uses the prescribed rank equality. -/
def ChartVertexOverlapMatrix (r l : cover.I₀) (s : (P.signature z).SortType) : Prop :=
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f l), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  let R := Γ(pullback (cover.f r) (cover.f l), ⊤)
  let target : Matrix.GeneralLinearGroup (Fin (P.rank z s)) R :=
    rankCastGL (R := R) (ranks s) ((E.comparison r l).matrices w (a.onSort s))
  let source : Matrix.GeneralLinearGroup (Fin (P.rank z s)) R := (D.comparison r l).matrices z s
  let left : Matrix.GeneralLinearGroup (Fin (P.rank z s)) R :=
    Matrix.GeneralLinearGroup.map (firstProjection r l).appTop.hom ((G r).matrices s)
  let right : Matrix.GeneralLinearGroup (Fin (P.rank z s)) R :=
    Matrix.GeneralLinearGroup.map (secondProjection r l).appTop.hom ((G l).matrices s)
  target * left = right * source

/-- The interpreted chart target frame is the original local target frame
with its specified rank relabeling. -/
theorem targetFrame_rankFrame (r : cover.I₀) (s : (P.signature z).SortType) :
    E.chartVertexTargetFrame (P := P) r z w a ranks s = rankFrame (ranks s) (E.frame r w (a.onSort s)) :=
  pullFrame_rankFrame (cover.X r).toSpecΓ (ranks s)
    (Realization.frame (E.chartNativeData r) w (a.onSort s))

/-- Pull back frames of matched ranks to read the restricted endpoint by its mapped GL matrix in
Theorem 8.6. -/
private theorem chartEndpoint_pullback {Y : Scheme.{u}} (r : cover.I₀) (f : Y ⟶ cover.X r)
    (s : (P.signature z).SortType) :
    (Scheme.Modules.pullback f).map ((D.chartVertexEndpoint E r z w a ranks (G r)).onSort s).hom =
      (frameGL (pullFreeFrame f (D.frame r z s))
        (pullFreeFrame f (rankFrame (ranks s) (E.frame r w (a.onSort s))))
        (Matrix.GeneralLinearGroup.map f.appTop.hom ((G r).matrices s))).hom := by
  have reading : ((D.chartVertexEndpoint E r z w a ranks (G r)).onSort s).hom =
      (frameGL (D.frame r z s) (E.chartVertexTargetFrame (P := P) r z w a ranks s) ((G r).matrices s)).hom :=
    D.chartVertexEndpoint_onSort_gl E r z w a ranks (G r) s
  rw [E.targetFrame_rankFrame (P := P) z w a ranks r s] at reading
  exact (congrArg (fun h => (Scheme.Modules.pullback f).map h) reading).trans
    (frameGL_pullback f (D.frame r z s) (rankFrame (ranks s) (E.frame r w (a.onSort s)))
      ((G r).matrices s))

/-- The original product equation and the square of the reconstructed sheaf
maps on the actual double overlap are equivalent, retaining both targets. -/
theorem chartVertexOverlapMatrix_iff_square (r l : cover.I₀) (s : (P.signature z).SortType) :
    ChartVertexOverlapMatrix D E z w a ranks G r l s ↔
      (Scheme.Modules.pullback (firstProjection r l)).map
          ((D.chartVertexEndpoint E r z w a ranks (G r)).onSort s).hom ≫
        (E.overlap r l w).hom.onSort (a.onSort s) =
      (D.overlap r l z).hom.onSort s ≫
        (Scheme.Modules.pullback (secondProjection r l)).map
          ((D.chartVertexEndpoint E l z w a ranks (G l)).onSort s).hom := by
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f l), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  let p := firstProjection r l
  let q := secondProjection r l
  let t := a.onSort s
  let R := Γ(pullback (cover.f r) (cover.f l), ⊤)
  let M : Matrix.GeneralLinearGroup (Fin (P.rank z s)) R :=
    rankCastGL (R := R) (ranks s) ((E.comparison r l).matrices w t)
  let N : Matrix.GeneralLinearGroup (Fin (P.rank z s)) R := (D.comparison r l).matrices z s
  let a₀ := pullFreeFrame p (D.frame r z s)
  let a₁ := pullFreeFrame q (D.frame l z s)
  let b₀ := pullFreeFrame p (rankFrame (ranks s) (E.frame r w t))
  let b₁ := pullFreeFrame q (rankFrame (ranks s) (E.frame l w t))
  have src : (D.overlap r l z).hom.onSort s = (frameGL a₀ a₁ N).hom := D.overlap_onSort r l z s
  have target : (E.overlap r l w).hom.onSort t =
      (frameGL (pullFreeFrame p (E.frame r w t)) (pullFreeFrame q (E.frame l w t))
        ((E.comparison r l).matrices w t)).hom := E.overlap_onSort r l w t
  have tgt : (E.overlap r l w).hom.onSort t = (frameGL b₀ b₁ M).hom := by
    refine target.trans ((congrArg Iso.hom
      (frameGL_rankFrame (ranks s) (pullFreeFrame p (E.frame r w t)) (pullFreeFrame q (E.frame l w t))
        ((E.comparison r l).matrices w t))).symm.trans ?_)
    exact congrArg₂ (fun x y => (frameGL x y M).hom)
      (pullFrame_rankFrame p (ranks s) (E.frame r w t)).symm
      (pullFrame_rankFrame q (ranks s) (E.frame l w t)).symm
  rw [chartEndpoint_pullback D E z w a ranks G r p s,
    chartEndpoint_pullback D E z w a ranks G l q s, src, tgt]
  exact (frameGL_square_iff a₀ b₀ a₁ b₁
    (Matrix.GeneralLinearGroup.map p.appTop.hom ((G r).matrices s))
    (Matrix.GeneralLinearGroup.map q.appTop.hom ((G l).matrices s)) N M).symm

/-- The raw matrix equations alone give the actual geometric compatibility
used to descend the local vertex isomorphisms. -/
theorem chartVertexGeometricCompatibility_iff_matrices :
    ChartVertexGeometricCompatibility D E z w a ranks G ↔
      ∀ r l s, ChartVertexOverlapMatrix D E z w a ranks G r l s := by
  constructor
  · intro h r l s
    exact (chartVertexOverlapMatrix_iff_square D E z w a ranks G r l s).2 (h r l s)
  · intro h r l s
    exact (chartVertexOverlapMatrix_iff_square D E z w a ranks G r l s).1 (h r l s)

/-- All tests are compatible precisely when the original raw matrix
comparison is compatible on each actual geometric double overlap. -/
theorem chartVertexEndpoint_compatible_iff_matrices :
    PolynomialMixedCompatible (P.equation z) (Q.equation w) (P.rank z) (Q.rank w)
      (P.degree z).toSheaf (Q.degree w).toSheaf cover (D.vertexData z) (E.vertexData w) a
      (fun r => (D.chartVertexEndpoint E r z w a ranks (G r)).toChange) ↔
    ∀ r l s, ChartVertexOverlapMatrix D E z w a ranks G r l s := by
  constructor
  · intro h r l s
    have test := h s (pullback.fst (cover.f r) (cover.f l) ≫ cover.f r)
      (r := r) (l := l) (pullback.fst (cover.f r) (cover.f l)) (pullback.snd (cover.f r) (cover.f l))
      rfl (pullback.condition (f := cover.f r) (g := cover.f l)).symm
    rw [D.originalGeometricCarrierTransition r l z s,
      E.originalGeometricCarrierTransition r l w (a.onSort s)] at test
    exact (chartVertexOverlapMatrix_iff_square D E z w a ranks G r l s).2 test
  · intro raw
    exact chartVertexEndpoint_compatible_of_geometric D E z w a ranks G
      ((chartVertexGeometricCompatibility_iff_matrices D E z w a ranks G).2 raw)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
