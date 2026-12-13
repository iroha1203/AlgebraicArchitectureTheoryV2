import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentNamedFixedC2
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeExecutionRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMarkedSquare

/-! # The whole Execution counit also recovers every independent named fixed mark -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (f : P.FixedBlock)

/-- Use the fixed names of Definition 8.5 to type the counit comparison with the prescribed fixed
arrow. -/
private abbrev fixedTheoryInclusion (f : P.FixedBlock) :=
  (P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f))

/-- On the exact same vertex model counit as the whole original Execution,
the actual effective fixed arrow is the independently prescribed original
full fixed arrow. The local input includes both original inverse matrices. -/
theorem affineNamedFixedC2_wholeCounit
    (c : SheafPolynomialEndpointIso (fixedTheoryInclusion f) (originalFixedSource P T f)
      (A.affineC2Model (P.fixedVertex f)))
    (recovery : ∀ (r : A.affineFppfCover.I₀) (s : (P.fixedSignature f).SortType),
      (Scheme.Modules.pullback (A.affineFppfCover.f r)).mapIso (c.onSort s) =
        (polynomialMixedNormalizedFixedReduct (P.equation (P.fixedVertex f))
          (P.rank (P.fixedVertex f)) (P.degree (P.fixedVertex f)).toSheaf
          A.affineFppfCover (A.affineVertexDatum (P.fixedVertex f)) (originalFixedSource P T f)
          (fixedTheoryInclusion f) (A.affineNamedFixedLocal f) r).onSort s)
    (s : (P.fixedSignature f).SortType) :
    (c.onSort s).hom ≫ (A.actualHomAtlas_modelIso A.affineFppfCover (P.fixedVertex f)).hom.onSort
      ((fixedTheoryInclusion f).onSort s) = ((A.fixedMark f).onSort s).hom := by
  let z := P.fixedVertex f
  let cover := A.affineFppfCover
  let t := (fixedTheoryInclusion f).onSort s
  let F := originalFixedSource P T f
  let modelIso := A.actualHomAtlas_modelIso cover z
  apply (actualCoverMap_eq_iff cover (F.carrierRank s).1.quasiCoherent
    ((A.model z).carrierRank t).1.quasiCoherent _ _).2
  intro r
  have mark := polynomialMixedFixedReduct_original_recovers (P.equation z) (P.rank z)
    (P.degree z).toSheaf cover (A.affineVertexDatum z) F (fixedTheoryInclusion f)
    (A.affineNamedFixedLocal f) c recovery r s
  have localWhole := (congrArg (fun h => h.onSort s) (A.affineNamedFixedLocal_eq f r))
  have vertex := congrArg (fun h => h.hom.onSort t)
    (actualC2Counit_pullback (P.equation z) (P.rank z) (P.degree z).toSheaf cover (A.model z) r)
  change (Scheme.Modules.pullback (cover.f r)).map (modelIso.hom.onSort t) =
    (polynomialDescendedLocalModelIso (P.equation z) (P.rank z) (P.degree z).toSheaf
      cover (A.affineVertexDatum z) r).hom.onSort t at vertex
  have vertexRead := vertex.trans (polynomialDescendedLocalModelIso_onSort (P.equation z)
    (P.rank z) (P.degree z).toSheaf cover (A.affineVertexDatum z) r t)
  change (Scheme.Modules.pullback (cover.f r)).map ((c.onSort s).hom ≫ modelIso.hom.onSort t) =
    (Scheme.Modules.pullback (cover.f r)).map ((A.fixedMark f).onSort s).hom
  rw [CategoryTheory.Functor.map_comp, vertexRead]
  exact congrArg Iso.hom (mark.trans localWhole)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
