import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSharedGlue
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFramedAtlas

/-! # The original shared frames satisfy the actual overlap squares

## Implementation notes

The common frame in each chart comes from one global frame. Taking
its inverse in the pulled module removes the free basis adjustment,
so the ordinary canonical transition square applies.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidatePointPairwise.RawPairwiseGL
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))
    (z : P.shape.Vertex) (s : (P.signature z).SortType) (hs : IsOriginalSharedSort P z s)

/-- Read the inverse shared frame on the actual pulled free module. -/
theorem originalFramedAtlas_freeMark (r : U.I₀) :
    ((A.originalFramedAtlas law U tests).chartFreeMark (U := U) z s r).hom =
      (Scheme.Modules.pullback (U.f r)).map (A.sharedFrame z s hs).inv := by
  change ((tests r).frame z s).inv ≫ (freeModuleSheafPullbackIso (U.f r) (P.rank z s)).inv = _
  rw [(tests r).shared z s hs]
  simp only [pullFreeFrame, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
