import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocallyMarkedAtlasEquiv
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent

/-! # Descent of the fixed identifications of a framed atlas

## Implementation notes

For Theorem 8.6 each fixed name has its own prescribed source. At the
target we use the very same vertex datum as the mixed generators. Thus
two names at one vertex share its counit, while their source maps can
be glued independently using the ordinary fixed reduct square.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : Scheme.AffineOpenCover.{u,u} T.left}
    (B : FramedNativeAtlas P (affineAtlasCover U))
    (marks : ∀ r, B.chartFixedIsos T r) (f : P.FixedBlock)

variable (compatible : PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
  (P.degree (P.fixedVertex f)).toSheaf
  (affineAtlasCover U) (B.native.vertex (P.fixedVertex f)) (originalFixedSource P T f)
  ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f))) (fun r => marks r f))

/-- Glue the compatible chart identifications for one fixed name to a
primitive-preserving isomorphism into the descended vertex reduct. -/
def gluedFixed : SheafPolynomialEndpointIso
    ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
    (originalFixedSource P T f) (B.native.descendedModel (P.fixedVertex f)) :=
  Classical.choose (polynomialMixedFixedReduct_existsUnique (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
    (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) (B.native.vertex (P.fixedVertex f))
    (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
    (fun r => marks r f) compatible).exists

/-- Pullback and the vertex counit recover the entire local carrier
isomorphism, including its inverse, for every sort of the fixed name. -/
theorem gluedFixed_recovers (r : U.I₀) (s : (P.fixedSignature f).SortType) :
    (Scheme.Modules.pullback (U.f r)).mapIso ((B.gluedFixed marks f compatible).onSort s) ≪≫
        polynomialDescendedLocalCarrierIso (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
          (P.degree (P.fixedVertex f)).toSheaf
          (affineAtlasCover U) (B.native.vertex (P.fixedVertex f)) r ((P.fixedNames f).val.onSort s) =
      (marks r f).onSort s :=
  polynomialMixedFixedReduct_original_recovers (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
    (P.degree (P.fixedVertex f)).toSheaf
    (affineAtlasCover U) (B.native.vertex (P.fixedVertex f)) (originalFixedSource P T f)
    ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f))) (fun j => marks j f)
    (B.gluedFixed marks f compatible)
    (Classical.choose_spec (polynomialMixedFixedReduct_existsUnique (P.equation (P.fixedVertex f))
      (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) (B.native.vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun j => marks j f) compatible).exists) r s

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
