import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointLocalData

/-! # Actual diagonal of the original GL descent datum -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal PolynomialCandidatePointOverlap

/-- The original pulled GL unit gives the actual identity before any
concrete chart model is substituted. All scheme-map equalities and the
matrix unit are the original diagonal data; no descent law is input. -/
private theorem pullHom_framed_unit
    {V : Theory.{u}} [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rank : V.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds V.signature}
    {X Y : Scheme.{u}} (A : SheafPolynomialModel X V rank d)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.str.carrier s)
    {p q : Y ⟶ X} (m : A.pullback p ⟶ A.pullback q)
    (G : PolynomialBasisFamily Γ(Y, ⊤) rank)
    (reading : ∀ s, m.onSort s = (canonicalPulledFrame rank A.str.carrier a p s).inv ≫
      (polynomialBasisSheafAutomorphismMulEquiv Y rank G s).hom ≫
        (canonicalPulledFrame rank A.str.carrier a q s).hom)
    (g : X ⟶ Y) (hp : g ≫ p = 𝟙 X) (hq : g ≫ q = 𝟙 X)
    (unit : PolynomialBasisFamily.mapRing g.appTop.hom G = 1) :
    pullHom (F := sheafPolynomialModelsPseudofunctor V rank d)
      m g (𝟙 X) (𝟙 X) hp hq = (𝟙 (A.pullback (𝟙 X))) := by
  apply SheafPolynomialHom.ext
  funext s
  rw [pullHom_framed A A a a m G reading g (𝟙 X) (𝟙 X) hp hq s, unit]
  change (((freeChartCarrierIsoBasisEquiv rank
      (fun s => (Scheme.Modules.pullback (𝟙 X)).obj (A.str.carrier s))
      (fun s => (Scheme.Modules.pullback (𝟙 X)).obj (A.str.carrier s))
      (canonicalPulledFrame rank A.str.carrier a (𝟙 X))
      (canonicalPulledFrame rank A.str.carrier a (𝟙 X))).symm 1) s).hom =
    𝟙 ((Scheme.Modules.pullback (𝟙 X)).obj (A.str.carrier s))
  exact freeChartCarrierIsoBasisEquiv_symm_component_one rank
    (fun s => (Scheme.Modules.pullback (𝟙 X)).obj (A.str.carrier s))
    (canonicalPulledFrame rank A.str.carrier a (𝟙 X)) 1 s rfl

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (T : Over (Spec (.of k))) (cover : FppfCover.{u,v} T.left)

namespace RawPairwiseGL
variable {P T cover} (D : RawPairwiseGL P T cover)

/-- The original diagonal matrix unit gives the identity on the same
actual polynomial pullback, before assembling its pairwise descent record. -/
theorem overlap_unit (v : P.shape.Vertex) (r : cover.I₀) :
    pullHom (F := sheafPolynomialModelsPseudofunctor (P.theory v) (P.rank v) (P.degree v).toSheaf)
      (D.overlap r r v).hom
      (pullback.lift (f := cover.f r) (g := cover.f r)
        (𝟙 (cover.X r)) (𝟙 (cover.X r)) (by simp))
      (𝟙 (cover.X r)) (𝟙 (cover.X r))
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) =
      (𝟙 ((D.model r v).pullback (𝟙 (cover.X r)))) := by
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r r)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f r), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r r)
  exact pullHom_framed_unit (D.model r v) (D.frame r v)
    (D.overlap r r v).hom ((D.comparison r r).matrices v)
    (D.overlap_onSort r r v)
    (pullback.lift (f := cover.f r) (g := cover.f r)
      (𝟙 (cover.X r)) (𝟙 (cover.X r)) (by simp))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (D.unit r v)

end RawPairwiseGL
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
