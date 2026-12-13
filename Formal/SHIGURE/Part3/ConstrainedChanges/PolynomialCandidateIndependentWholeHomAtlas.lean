import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMapCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateBoundedPullbackRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent

/-! # The exact native descent atlas of any independently specified diagram -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointOverlap

section Mixed
variable {σ τ : Signature.{u}} [IsEmpty σ.Rel] [IsEmpty σ.Partial] [IsEmpty τ.Rel] [IsEmpty τ.Partial]
    {I J : Type u} (L : I → ActualPolynomialEquation σ) (K : J → ActualPolynomialEquation τ)
    (m : σ.SortType → ℕ) (n : τ.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds σ) (e : SheafPolynomialDegreeBounds τ)
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : SheafPolynomialModel X (equationTheory L) m d)
    (N : SheafPolynomialModel X (equationTheory K) n e)
    (a : Interpretation (equationTheory L) (equationTheory K)) (H : SheafPolynomialChange a M N)

/-- Canonical local data of an arbitrary original mixed change satisfy the
existing C2 generator compatibility condition. Both carrier transitions
are the literal original canonical module transitions. -/
theorem actualMixedChange_compatible :
    PolynomialMixedCompatible L K m n d e cover
      ((fppfPolynomialComparison (equationTheory L) m d cover).obj M)
      ((fppfPolynomialComparison (equationTheory K) n e cover).obj N) a
      (fun r => H.pullback (cover.f r)) := by
  intro s Y q r l p b hp hb
  let t := a.onSort s
  let D := (fppfPolynomialComparison (equationTheory L) m d cover).obj M
  let E := (fppfPolynomialComparison (equationTheory K) n e cover).obj N
  have source := (polynomialCarrierDescentData_hom (equationTheory L) m d cover D q p b hp hb s).trans
    (polynomialComparison_hom_onSort (equationTheory L) m d cover M q p b hp hb s)
  have target := (polynomialCarrierDescentData_hom (equationTheory K) n e cover E q p b hp hb t).trans
    (polynomialComparison_hom_onSort (equationTheory K) n e cover N q p b hp hb t)
  let h₁ := (Scheme.Modules.pullback p).map ((Scheme.Modules.pullback (cover.f r)).map (H.onSort s))
  let h₂ := (Scheme.Modules.pullback b).map ((Scheme.Modules.pullback (cover.f l)).map (H.onSort s))
  exact (congrArg (fun u => h₁ ≫ u) target).trans
    ((actualCoverModuleMap_comm cover (M.carrierRank s).1.quasiCoherent
      (N.carrierRank t).1.quasiCoherent (H.onSort s) q p b hp hb).trans
      (congrArg (fun u => u ≫ h₂) source.symm))

end Mixed

namespace IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (cover : FppfCover.{u,v} T.left)

/-- The original actual finite locally free diagram gives an atlas on every
actual fppf cover, in particular any common refinement of two affine covers.
The endpoints and mixed H are the original independent pulled data. -/
noncomputable def actualHomAtlas : PolynomialCandidateLocalDiagram P cover where
  vertex z := (fppfPolynomialComparison (P.theory z) (P.rank z) (P.degree z).toSheaf cover).obj (A.model z)
  edge e r := (A.edge e).pullback (cover.f r)

/-- Recover the affine view of every original named path by its whole
native restriction. This path comparison works on any actual cover. -/
noncomputable def actualHomAtlas_pathIso (r : cover.I₀) :
    Paths.lift A.originalEdges ⋙ nativePolynomialPullback (cover.f r) ≅
      (A.actualHomAtlas cover).localPaths r :=
  nativePathsRecoveryOfFormula A.originalEdges ((A.actualHomAtlas cover).localEdges r)
    (nativePolynomialPullback (cover.f r))
    (fun z => boundedPullbackVertexIso (S := polynomialCandidateVertexTheory P z) (cover.f r) (A.model z))
    (fun {z w} f => boundedGeneratorPullbackSquare (cover.f r)
      (S := polynomialCandidateVertexTheory P z) (T := polynomialCandidateVertexTheory P w)
      (P.interpretation ⟨z, w, f⟩) (A.model z) (A.model w) (A.edge ⟨z, w, f⟩))

/-- Transfer path relations by the pullback isomorphism for the local laws of actualHomAtlas in
Theorem 8.6. -/
private theorem actualHomAtlas_relations (law : A.OriginalRelations) (r : cover.I₀) :
    P.shape.RespectsRelations ((A.actualHomAtlas cover).localPaths r) := by
  intro rel
  let I := A.actualHomAtlas_pathIso cover r
  apply (cancel_epi (I.hom.app (P.shape.source rel))).1
  exact (I.hom.naturality (P.shape.left rel)).symm.trans
    ((congrArg (fun f => (nativePolynomialPullback (cover.f r)).map f ≫ I.hom.app (P.shape.target rel))
      (law rel)).trans (I.hom.naturality (P.shape.right rel)))

/-- The real atlas satisfies the ordinary descent engine's edge and
relation laws, derived from the independent original whole diagram. -/
theorem actualHomAtlas_laws (law : A.OriginalRelations) : (A.actualHomAtlas cover).Laws :=
  PolynomialCandidateLocalDiagram.lawsOfConditions (A.actualHomAtlas cover)
    (fun e => actualMixedChange_compatible (P.equation e.1) (P.equation e.2.1)
      (P.rank e.1) (P.rank e.2.1) (P.degree e.1).toSheaf (P.degree e.2.1).toSheaf cover
      (A.model e.1) (A.model e.2.1) (P.interpretation e) (A.edge e))
    (A.actualHomAtlas_relations cover law)

end IndependentMarkedDiagram
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
