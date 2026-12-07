import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointLocalLaws

/-! # Original polynomial diagram comparisons on the actual cover -/

section

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- The original points and original GL generate the actual global native
diagram on the full original path quotient. -/
def originalDescendedDiagram :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics T.left) :=
  D.localDiagram.descendedDiagram D.originalPointLocalLaws

/-- Each occurrence of an original vertex in the execution category reads
the bounded model generated from its original ordinary descent datum. -/
theorem originalDescendedDiagram_obj (v : P.shape.Vertex) :
    D.originalDescendedDiagram.obj ((Quotient.functor P.shape.NamedRelation).obj v) =
      ⟨polynomialCandidateVertexTheory P v, LocallyFreePolynomialModels.ofBounded (D.globalModel v)⟩ :=
  rfl

/-- The actual execution arrow of each original path is its native descended
path action, including paths identified by the original named relations. -/
theorem originalDescendedDiagram_path {v w : P.shape.Vertex} (p : Quiver.Path v w) :
    D.originalDescendedDiagram.map ((Quotient.functor P.shape.NamedRelation).map p) =
      (D.localDiagram.descendedPaths D.originalPointLocalLaws).map p :=
  D.localDiagram.descendedDiagram_map_path D.originalPointLocalLaws p

/-- The full native arrow of each original generator retains the original
mixed H produced on the same descended endpoints. -/
theorem originalDescendedDiagram_generator (e : P.shape.Edge) :
    D.originalDescendedDiagram.map
        ((Quotient.functor P.shape.NamedRelation).map e.2.2.toPath) =
      (D.localDiagram.descendedEdges D.originalPointLocalLaws).map e.2.2 :=
  (D.originalDescendedDiagram_path e.2.2.toPath).trans
    (Paths.lift_toPath (D.localDiagram.descendedEdges D.originalPointLocalLaws) e.2.2)

/-- The carrier comparison source for global descent recovers the original
geometric overlap isomorphism as a whole map, before any GL readout. -/
theorem originalGeometricTransition (r l : cover.I₀) (v : P.shape.Vertex) :
    descentOverlapIso (D.vertexData v) r l = D.overlap r l v :=
  (D.pairwise v).toDescentData_overlapIso r l

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

end

end

section

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

open PolynomialCandidatePointLocal

/-- The actual affine realization satisfies the relations of the original
candidate through the all-algebra affine path readout. -/
private theorem originalAffineChartRelations (r : cover.I₀) :
    P.shape.RespectsRelations (realizedPaths P (D.chartNativeData r)) := by
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  exact realizedPaths_relations P (P.chartPointCandidateEquiv (D.point r)).toSemantic

/-- Each original chart has its explicit affine realization on the original
execution category. -/
def originalAffineChartDiagram (r : cover.I₀) :
    P.shape.Execution ⥤
      TotalCategory (sheafPolynomialDiagramSemantics (Spec (.of Γ(cover.X r, ⊤)))) :=
  P.shape.descend (realizedPaths P (D.chartNativeData r)) (D.originalAffineChartRelations r)

/-- The Γ–Spec pullback comparison holds on the whole execution quotient,
including the original named relations and both directions of the endpoint maps. -/
def originalLocalChartRecovery (r : cover.I₀) :
    D.originalAffineChartDiagram r ⋙ nativePolynomialPullback (cover.X r).toSpecΓ ≅
      D.localDiagram.localDiagram D.originalPointLocalLaws r :=
  Quotient.natIsoLift P.shape.NamedRelation (D.chartPathRecovery r)

/-- Restriction of the actual global execution recovers the whole original
affine candidate on the original cover member. -/
def originalDescendedChartRecovery (r : cover.I₀) :
    D.originalDescendedDiagram ⋙ nativePolynomialPullback (cover.f r) ≅
      D.originalAffineChartDiagram r ⋙ nativePolynomialPullback (cover.X r).toSpecΓ :=
  D.localDiagram.nativeDiagramRecovery D.originalPointLocalLaws r ≪≫
    (D.originalLocalChartRecovery r).symm

/-- The affine diagram used by the actual chart recovery has the original
point's complete raw coefficient, rectangular matrix, and parameter arrays. -/
theorem originalChartRaw_recovers (r : cover.I₀) :
    letI : Algebra k Γ(cover.X r, ⊤) :=
      SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
    PolynomialCandidateFullObject.rawData (R := Γ(cover.X r, ⊤)) P
      (Realization.model (D.chartNativeData r)) (Realization.edge (D.chartNativeData r))
      (Realization.frame (D.chartNativeData r)) (Realization.parameter (D.chartNativeData r)) =
      (P.chartPointCandidateEquiv (D.point r)).data := by
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  exact PolynomialCandidatePointLocal.raw_recovers P (D.point r)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

end

end
