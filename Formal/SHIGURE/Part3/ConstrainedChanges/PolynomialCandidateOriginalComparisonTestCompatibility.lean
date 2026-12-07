import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonVertex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapTestCarrierTransition
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapModulePullbackSquare

/-! # Chart comparison compatibility on arbitrary tests

The geometric compatibility square for the original chart GL extends to
all tests by the actual pullback composition isomorphisms. The construction
uses the same chart endpoint on each incident cover member.
-/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (E : RawPairwiseGL Q T cover)
    (z : P.shape.Vertex) (w : Q.shape.Vertex)
    (a : Interpretation (P.theory z) (Q.theory w))
    (ranks : ∀ s, Q.rank w (a.onSort s) = P.rank z s)
    (G : ∀ r : cover.I₀, ChartVertexGL D E r z w a ranks)

local notation "C" => fun r => chartVertexEndpoint D E r z w a ranks (G r)

/-- The geometric carrier compatibility square is on the actual common
    double overlap of the two original descent inputs. -/
def ChartVertexGeometricCompatibility : Prop :=
  ∀ (r l : cover.I₀) (s : (P.signature z).SortType),
    (Scheme.Modules.pullback (pullback.fst (cover.f r) (cover.f l))).map
      (((C) r).onSort s).hom ≫ (E.overlap r l w).hom.onSort (a.onSort s) =
    (D.overlap r l z).hom.onSort s ≫
      (Scheme.Modules.pullback (pullback.snd (cover.f r) (cover.f l))).map
        (((C) l).onSort s).hom

/-- The original geometric chart comparison yields the compatibility field
    of the local Hom on every test through the prescribed overlap lift. -/
theorem chartVertexEndpoint_compatible_of_geometric
    (geometric : ChartVertexGeometricCompatibility D E z w a ranks G) :
    PolynomialMixedCompatible (P.equation z) (Q.equation w) (P.rank z) (Q.rank w)
      (P.degree z).toSheaf (Q.degree w).toSheaf cover (D.vertexData z) (E.vertexData w) a
      (fun r => ((C) r).toChange) := by
  intro s Y q r l p t hp ht
  rw [D.testCarrierTransition q p t hp ht z s,
    E.testCarrierTransition q p t hp ht w (a.onSort s)]
  exact modulePullbackSquare_along
    (pullback.fst (cover.f r) (cover.f l)) (pullback.snd (cover.f r) (cover.f l))
    (pullback.lift p t (hp.trans ht.symm)) p t (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (((C) r).onSort s).hom (((C) l).onSort s).hom
    ((D.overlap r l z).hom.onSort s) ((E.overlap r l w).hom.onSort (a.onSort s))
    (geometric r l s)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
