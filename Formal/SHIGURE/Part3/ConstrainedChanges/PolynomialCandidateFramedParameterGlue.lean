import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNativeAtlasCore
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumGlue
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterCarrierCounit

/-! # Descent of retained parameters in a framed atlas for Theorem 8.6

## Implementation notes

Definition 8.5 places each retained section in a specified vertex and sort.
Use the module counit of that vertex in Proposition 7.9. Gluing a separate
target module would require a further comparison with the carrier of the
descended diagram. The overlap condition concerns just this parameter.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {U : X.AffineOpenCover}
    (B : FramedNativeAtlas P (affineAtlasCover U)) (p : P.Parameter)

variable (compatible : ParameterDatumCompatible (affineAtlasCover U)
    (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
      (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf
      (affineAtlasCover U) (B.native.vertex (P.parameterVertex p)) (P.parameterSort p))
    (fun r => B.param r p))

include compatible in
/-- The module-map descent of Proposition 7.9, with the target counit
evaluated at the parameter sort of the original framed atlas. -/
private theorem exists_gluedParameter :
    ∃ H : Marked.freeModuleSheaf X 1 ⟶ (B.native.descendedModel (P.parameterVertex p)).str.carrier
        (P.parameterSort p),
      ∀ r : U.I₀, (Scheme.Modules.pullback (U.f r)).map H ≫
        (polynomialDescendedLocalCarrierIso (P.equation (P.parameterVertex p))
          (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf
          (affineAtlasCover U) (B.native.vertex (P.parameterVertex p)) r (P.parameterSort p)).hom =
        (freeModuleSheafPullbackIso (U.f r) 1).hom ≫ B.param r p := by
  obtain ⟨H, recovers⟩ := exists_freeParameter_of_fppf (affineAtlasCover U)
    (polynomialParameterCarrierQC (P.equation (P.parameterVertex p))
      (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf
      (affineAtlasCover U) (B.native.vertex (P.parameterVertex p)) (P.parameterSort p)).property
    (polynomialParameterCarrierCounit (P.equation (P.parameterVertex p))
      (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf
      (affineAtlasCover U) (B.native.vertex (P.parameterVertex p)) (P.parameterSort p))
    (fun r => B.param r p) compatible
  refine ⟨H, fun r => ?_⟩
  have component := polynomialParameterCarrierCounit_on_member
    (P.equation (P.parameterVertex p)) (P.rank (P.parameterVertex p))
    (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
    (B.native.vertex (P.parameterVertex p)) (P.parameterSort p) r
  exact (congrArg (fun h => (Scheme.Modules.pullback (U.f r)).map H ≫ h) component.symm).trans
    (recovers r)

/-- Glue the compatible local sections of Definition 8.5 into the same
descended vertex used for all incident mixed generators in Theorem 8.6. -/
def gluedParameter :
    Marked.freeModuleSheaf X 1 ⟶ (B.native.descendedModel (P.parameterVertex p)).str.carrier
      (P.parameterSort p) :=
  Classical.choose (B.exists_gluedParameter p compatible)

/-- Theorem 8.6, retained-section recovery. The carrier counit sends the
restriction of the glued section to the supplied section in the free line frame. -/
theorem gluedParameter_recovers (r : U.I₀) :
    (Scheme.Modules.pullback (U.f r)).map (B.gluedParameter p compatible) ≫
      (polynomialDescendedLocalCarrierIso (P.equation (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf
        (affineAtlasCover U) (B.native.vertex (P.parameterVertex p)) r (P.parameterSort p)).hom =
      (freeModuleSheafPullbackIso (U.f r) 1).hom ≫ B.param r p :=
  Classical.choose_spec (B.exists_gluedParameter p compatible) r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
