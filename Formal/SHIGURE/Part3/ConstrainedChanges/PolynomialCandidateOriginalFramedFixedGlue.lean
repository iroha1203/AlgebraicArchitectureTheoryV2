import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedFixedGlue
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverFixedCounit

/-! # The original fixed isomorphisms in a prescribed affine atlas

## Implementation notes

In Theorem 8.6 the original chart tests choose the coordinates for each
identification. Its underlying map is the pullback of the independent
global mark. The canonical comparison therefore supplies the overlap
square on this cover, and its counit compares the glued mark with the
original one on the base.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r)) (f : P.FixedBlock)

/-- The actual fixed marks on the given tests satisfy the descent square
for the same vertex transitions as the original mixed diagram. -/
theorem originalFramedAtlas_fixedCompatible :
    PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf
      (affineAtlasCover U) ((A.originalFramedAtlas law U tests).native.vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun r => A.affineFixedMark (OriginalAffineTest.toFramedAffineChart A (tests r)) f) :=
  fixedReduct_compatible_on_comparison (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
    (P.degree (P.fixedVertex f)).toSheaf
    (affineAtlasCover U) (originalFixedSource P T f) (A.model (P.fixedVertex f))
      ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
    (fun r => A.affineFixedMark (OriginalAffineTest.toFramedAffineChart A (tests r)) f)
    (actualCoverEndpointRestrict ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (affineAtlasCover U) (A.fixedMark f)).property

/-- The vertex counit carries the glued identification back to the
original whole fixed isomorphism, for every choice of chart tests. -/
theorem originalFramedAtlas_gluedFixed :
    SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl (originalFixedSource P T f))
      (actualC2Counit (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f)) (P.degree (P.fixedVertex f)).toSheaf
        (affineAtlasCover U) (A.model (P.fixedVertex f))).symm
      ((A.originalFramedAtlas law U tests).gluedFixed (T := T)
        (fun r => A.affineFixedMark (OriginalAffineTest.toFramedAffineChart A (tests r))) f
        (A.originalFramedAtlas_fixedCompatible law U tests f)) = A.fixedMark f := by
  let E := actualCoverEndpointEquiv (A := originalFixedSource P T f) (B := A.model (P.fixedVertex f))
    ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f))) (affineAtlasCover U)
  exact (fixedCounitOnCover_eq (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
    (P.degree (P.fixedVertex f)).toSheaf
    (affineAtlasCover U) (originalFixedSource P T f) (A.model (P.fixedVertex f))
      ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (E (A.fixedMark f))).trans (E.symm_apply_apply (A.fixedMark f))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
