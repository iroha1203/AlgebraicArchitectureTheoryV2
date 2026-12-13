import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonChartModel
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartEndpoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback

/-! # The actual local vertex of an original chart comparison

The independent chart GL and its primitive equations construct the whole
endpoint on the two realized local models. Reading the affine models changes
only the model indices of the same preserving GL.
-/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal
open PolynomialTotalTerminals PolynomialIndexedEndpointMatrices

/-- Use the rank agreement of Definition 8.5 to express the pullback of the target model at the
source ranks. -/
private abbrev interpretedAtRank {R : Type u} [CommRing R] {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    (a : Interpretation S U) (ranks : ∀ s, n (a.onSort s) = m s)
    (B : NaturalModel R U n) : NaturalModel R S m :=
  modelAtRank ((interpretationPullbackFunctor a).obj ⟨n, B⟩) m (funext ranks)

/-- Transport a whole preserving basis family through both actual model equalities. -/
def reindexModelBasis {R : Type u} [CommRing R] {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    (a : Interpretation S U) (ranks : ∀ s, n (a.onSort s) = m s)
    {A A' : NaturalModel R S m} {B B' : NaturalModel R U n}
    (hA : A = A') (hB : B = B') (G : ModelBasisComparison A' (interpretedAtRank a ranks B')) :
    ModelBasisComparison A (interpretedAtRank a ranks B) := by
  cases hA
  cases hB
  exact G

/-- Transporting the two model indices retains every full matrix entry. -/
theorem reindexModelBasis_matrices {R : Type u} [CommRing R] {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    (a : Interpretation S U) (ranks : ∀ s, n (a.onSort s) = m s)
    {A A' : NaturalModel R S m} {B B' : NaturalModel R U n}
    (hA : A = A') (hB : B = B') (G : ModelBasisComparison A' (interpretedAtRank a ranks B')) :
    (reindexModelBasis a ranks hA hB G).matrices = G.matrices := by
  cases hA
  cases hB
  rfl

section AffineModels

variable {R : Type u} [CommRing R] {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds U.signature)
    (A : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) U n e.toSheaf)
    (af : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
    (bf : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
    (a : Interpretation S U) (ranks : ∀ s, n (a.onSort s) = m s)
    {A₀ : NaturalModel R S m} {B₀ : NaturalModel R U n}
    (readA : A.toSpecNaturalModel d af = A₀) (readB : B.toSpecNaturalModel e bf = B₀)
    (G : ModelBasisComparison A₀ (interpretedAtRank a ranks B₀))

/-- Use both affine readout equalities to realize a preserving basis comparison on the given models
in Theorem 8.6. -/
private def endpointFromChartReadout : SheafPolynomialEndpointIso a A B :=
  PolynomialCandidateChartEndpoints.ofBasis (d := d) (e := e) (A := A) (B := B)
    (source := af) (target := bf) (a := a) (ranks := ranks) (reindexModelBasis a ranks readA readB G)

/-- Reindexing preserves entries, so the endpoint on each sort uses the input matrices of Theorem
8.6. -/
private theorem endpointFromChartReadout_onSort (s : S.signature.SortType) :
    (endpointFromChartReadout d e A B af bf a ranks readA readB G).onSort s =
      ((specFreeChartCarrierIsoBasisEquiv m A.str.carrier (fun t => B.str.carrier (a.onSort t)) af
        (PolynomialCandidateChartEndpoints.targetFrame (e := e) (B := B) (target := bf)
          (a := a) (ranks := ranks))).symm G.matrices) s :=
  congrArg (fun H => ((specFreeChartCarrierIsoBasisEquiv m A.str.carrier
    (fun t => B.str.carrier (a.onSort t)) af
    (PolynomialCandidateChartEndpoints.targetFrame (e := e) (B := B) (target := bf)
      (a := a) (ranks := ranks))).symm H) s)
    (reindexModelBasis_matrices a ranks readA readB G)

end AffineModels

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (r : cover.I₀) (z : P.shape.Vertex) (w : Q.shape.Vertex)
    (a : Interpretation (P.theory z) (Q.theory w))
    (ranks : ∀ s, Q.rank w (a.onSort s) = P.rank z s)

/-- An original preserving full matrix family between the native models of
    the two independent points on the same cover member. -/
abbrev ChartVertexGL :=
  ModelBasisComparison ((D.chartNativeData r).models z)
    (interpretedAtRank a ranks ((E.chartNativeData r).models w))

variable (G : ChartVertexGL D E r z w a ranks)

local notation "srcModel" => Realization.model (D.chartNativeData r) z
local notation "dstModel" => Realization.model (E.chartNativeData r) w
local notation "srcFrame" => Realization.frame (D.chartNativeData r) z
local notation "dstFrame" => Realization.frame (E.chartNativeData r) w

/-- The affine sheaf endpoint is generated by the original chart GL, using
    the two actual frames and the specified rank correspondence. -/
def affineChartVertexEndpoint : SheafPolynomialEndpointIso a srcModel dstModel :=
  endpointFromChartReadout (R := Γ(cover.X r, ⊤)) (S := P.theory z) (U := Q.theory w)
    (m := P.rank z) (n := Q.rank w) (P.degree z) (Q.degree w)
    srcModel dstModel srcFrame dstFrame a ranks
    (A₀ := (D.chartNativeData r).models z) (B₀ := (E.chartNativeData r).models w)
    (D.chartNativeModel_recovers r z) (E.chartNativeModel_recovers r w) G

/-- The affine carrier maps reconstruct the same original full matrix family. -/
theorem affineChartVertexEndpoint_onSort_basis (s : (P.signature z).SortType) :
    (affineChartVertexEndpoint D E r z w a ranks G).onSort s =
      ((specFreeChartCarrierIsoBasisEquiv (P.rank z) (srcModel).str.carrier
        (fun t => (dstModel).str.carrier (a.onSort t)) srcFrame
        (PolynomialCandidateChartEndpoints.targetFrame (e := Q.degree w) (B := dstModel)
          (target := dstFrame) (a := a) (ranks := ranks))).symm G.matrices) s :=
  endpointFromChartReadout_onSort (R := Γ(cover.X r, ⊤)) (S := P.theory z) (U := Q.theory w)
    (m := P.rank z) (n := Q.rank w) (P.degree z) (Q.degree w)
    srcModel dstModel srcFrame dstFrame a ranks
    (A₀ := (D.chartNativeData r).models z) (B₀ := (E.chartNativeData r).models w)
    (D.chartNativeModel_recovers r z) (E.chartNativeModel_recovers r w) G s

/-- This endpoint is on the two actual cover models used by the local diagrams. -/
def chartVertexEndpoint : SheafPolynomialEndpointIso a (D.model r z) (E.model r w) :=
  (affineChartVertexEndpoint D E r z w a ranks G).pullback (cover.X r).toSpecΓ

/-- Pullback retains the whole framed affine carrier isomorphism. -/
theorem chartVertexEndpoint_onSort (s : (P.signature z).SortType) :
    (chartVertexEndpoint D E r z w a ranks G).onSort s =
      (Scheme.Modules.pullback (cover.X r).toSpecΓ).mapIso
        ((affineChartVertexEndpoint D E r z w a ranks G).onSort s) := rfl

variable (α : P.theory z ≅ Q.theory w) (ha : Theory.ofInterpretation a = α.hom)

/-- The original theory isomorphism and the reconstructed chart GL give
    the actual whole endpoint between the two local diagram vertices. -/
def chartVertexTotalEndpoint : TotalEndpointIso
    (sheafPolynomialDiagramSemantics (cover.X r))
    (D.localDiagram.localVertex r z) (E.localDiagram.localVertex r w) :=
  boundedModeEndpoint a α ha (D.model r z) (E.model r w)
    (chartVertexEndpoint D E r z w a ranks G)

/-- The native endpoint retains the original theory isomorphism. -/
theorem chartVertexTotalEndpoint_theory :
    (chartVertexTotalEndpoint D E r z w a ranks G α ha).theoryIso =
      ObjectProperty.isoMk _ (X := polynomialCandidateVertexTheory P z)
        (Y := polynomialCandidateVertexTheory Q w) α := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
