import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedFreeSourceCounit

/-! # The same full execution comparison preserves all original marks

## Implementation notes

The vertex maps are exactly those used by the original execution
recovery. Each fixed name, shared frame and retained section is tested
on the same supplied affine cover of Theorem 8.6.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

open PolynomialCandidatePointPairwise

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- Each glued fixed isomorphism agrees through the actual vertex counit. -/
theorem regluedDiagram_fixed (f : P.FixedBlock) :
    SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl (originalFixedSource P T f))
      (A.actualHomAtlas_modelIso (affineAtlasCover U) (P.fixedVertex f)).symm
      ((A.regluedDiagram law U tests).fixedMark f) = A.fixedMark f :=
  A.originalFramedAtlas_gluedFixed law U tests f

/-- Shared frames on the reconstructed diagram recover the given
global frame under the same counit used by the mixed action. -/
theorem regluedDiagram_shared (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (hs : IsOriginalSharedSort P z s) :
    ((A.regluedDiagram law U tests).sharedFrame z s hs).hom ≫
      (A.actualHomAtlas_modelIso (affineAtlasCover U) z).hom.onSort s = (A.sharedFrame z s hs).hom := by
  apply recoverFreeSourceMark (P.equation z) (P.rank z) (P.degree z).toSheaf
    (affineAtlasCover U) (A.model z) s (P.rank z s)
  intro r
  have h := (A.originalFramedAtlas law U tests).gluedDiagram_frames (T := T) (U := U)
    (A.actualHomAtlas_laws (affineAtlasCover U) law) (A.originalFramedAtlas_shared law U tests)
    (fun j => A.affineFixedMark (OriginalAffineTest.toFramedAffineChart A (tests j)))
    (A.originalFramedAtlas_fixedCompatible law U tests)
    (A.originalFramedAtlas_sharedCompatible law U tests)
    (A.originalFramedAtlas_parameter_compatible law U tests) z s hs r
  have frames := congrArg Iso.hom (h.trans ((tests r).shared z s hs))
  exact (Category.assoc _ _ _).symm.trans frames

/-- The same comparison recovers the actual global parameter map. -/
theorem regluedDiagram_parameter (p : P.Parameter) :
    (A.regluedDiagram law U tests).parameter p ≫
      (A.actualHomAtlas_modelIso (affineAtlasCover U) (P.parameterVertex p)).hom.onSort (P.parameterSort p) =
        A.parameter p := by
  let z := P.parameterVertex p
  apply recoverFreeSourceMark (P.equation z) (P.rank z) (P.degree z).toSheaf
    (affineAtlasCover U) (A.model z) (P.parameterSort p) 1
  intro r
  let e := freeModuleSheafPullbackIso (U.f r) 1
  have h := (A.originalFramedAtlas law U tests).gluedParameter_recovers p
    (A.originalFramedAtlas_parameter_compatible law U tests p) r
  exact (congrArg (fun f => e.inv ≫ f) h).trans (e.inv_hom_id_assoc _)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
