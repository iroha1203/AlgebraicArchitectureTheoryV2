import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateBoundedPullbackRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent

/-! # The independently given whole Execution on the actual common charts -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (r : A.affineCover.I₀)

/-- The chart action has the independently pulled original vertex models
and the independently pulled original mixed H at every generator. -/
noncomputable def affineOriginalEdges :
    P.shape.Vertex ⥤q TotalCategory (sheafPolynomialDiagramSemantics (Spec (A.affineCover.X r))) where
  obj z := ⟨polynomialCandidateVertexTheory P z,
    LocallyFreePolynomialModels.ofBounded (T := (polynomialCandidateVertexTheory P z).obj)
      (A.affinePulledModel (A.affineChart r) z)⟩
  map {z w} f := boundedSheafPolynomialPrimitiveEdge (X := Spec (A.affineCover.X r))
    (S := polynomialCandidateVertexTheory P z) (T := polynomialCandidateVertexTheory P w)
    (m := P.rank z) (n := P.rank w) (d := (P.degree z).toSheaf) (e := (P.degree w).toSheaf)
    (P.interpretation ⟨z, w, f⟩) (A.affinePulledModel (A.affineChart r) z) (A.affinePulledModel (A.affineChart r) w)
    (A.affinePulledEdge (A.affineChart r) ⟨z, w, f⟩)

/-- The whole original path action after pullback is the actual path action
of the independently pulled models and mixed generators. -/
noncomputable def affineOriginalPathIso :
    Paths.lift A.originalEdges ⋙ nativePolynomialPullback (A.affineCover.f r) ≅
      Paths.lift (A.affineOriginalEdges r) :=
  nativePathsRecoveryOfFormula A.originalEdges (A.affineOriginalEdges r)
    (nativePolynomialPullback (A.affineCover.f r))
    (fun z => boundedPullbackVertexIso (S := polynomialCandidateVertexTheory P z) (A.affineCover.f r) (A.model z))
    (fun {z w} f => boundedGeneratorPullbackSquare (A.affineCover.f r)
      (S := polynomialCandidateVertexTheory P z) (T := polynomialCandidateVertexTheory P w)
      (P.interpretation ⟨z, w, f⟩) (A.model z) (A.model w) (A.edge ⟨z, w, f⟩))

/-- The original named relations on the independent global action imply
the named relations between the actual affine pulled generators. -/
theorem affineOriginalRelations (law : A.OriginalRelations) :
    P.shape.RespectsRelations (Paths.lift (A.affineOriginalEdges r)) := by
  intro rel
  let ε := A.affineOriginalPathIso r
  apply (cancel_epi (ε.hom.app (P.shape.source rel))).1
  exact (ε.hom.naturality (P.shape.left rel)).symm.trans
    ((congrArg (fun f => (nativePolynomialPullback (A.affineCover.f r)).map f ≫ ε.hom.app (P.shape.target rel))
      (law rel)).trans (ε.hom.naturality (P.shape.right rel)))

/-- The same chart readout extends to all arrows of the original
Execution quotient, with the original natural isomorphism. -/
noncomputable def affineOriginalExecutionIso (law : A.OriginalRelations) :
    A.originalExecution law ⋙ nativePolynomialPullback (A.affineCover.f r) ≅
      P.shape.descend (Paths.lift (A.affineOriginalEdges r)) (A.affineOriginalRelations r law) :=
  Quotient.natIsoLift P.shape.NamedRelation (A.affineOriginalPathIso r)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
