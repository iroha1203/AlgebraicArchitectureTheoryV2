import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGluedDiagramCongruence

/-! # The independent diagram supplies every marked overlap of its arrays

## Implementation notes

For Theorem 8.6 the charts of an original diagram should enter
evaluation without requiring any new compatibility assumptions.
Use the readback of the fixed identifications and the retained columns
before invoking the actual cover comparison.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidatePointPairwise
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- For extraction in Theorem 8.6 the given frames supply coordinates for each fixed name
separately.
Use each original identification with its own prescribed source frame. -/
def originalFixedArrays (r : U.I₀) : (A.originalExplicitAtlas law U tests).chartFixedArrays T r :=
  A.affineFixedIdentificationMatrices (OriginalAffineTest.toFramedAffineChart A (tests r))

/-- This inverse law for Theorem 8.6 uses the isomorphism condition on the given fixed maps.
The full family of decoded fixed maps recovers the actual pullbacks. -/
theorem originalFixedArrays_recovered :
    (fun r f => ((A.originalExplicitAtlas law U tests).fixedIdentificationEquiv T r f).symm
      ((A.originalFixedArrays law U tests) r f)) =
      (fun r f => A.affineFixedMark (OriginalAffineTest.toFramedAffineChart A (tests r)) f) :=
  funext fun r => funext (A.originalExplicitAtlas_fixedMark law U tests r)

/-- This gluing lemma for Theorem 8.6 uses the pullbacks of one global fixed identification per
name.
Every fixed block of the actual arrays satisfies the original
overlap equation for the vertex to which it belongs. -/
theorem originalFixedArrays_compatible (f : P.FixedBlock) :
    PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) ((A.originalExplicitAtlas law U tests).vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun r => ((A.originalExplicitAtlas law U tests).fixedIdentificationEquiv T r f).symm ((A.originalFixedArrays law U tests) r f)) := by
  have read := funext fun r => A.originalExplicitAtlas_fixedMark law U tests r f
  exact Eq.mpr (congrArg (PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) ((A.originalExplicitAtlas law U tests).vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))) read)
    (A.originalFramedAtlas_fixedCompatible law U tests f)

/-- This gluing lemma for Theorem 8.6 uses the restrictions of the given global section.
The parameter decoded from the array satisfies its original overlap
condition on the same vertex datum. -/
theorem originalColumns_compatible (p : P.Parameter) :
    ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
        ((A.originalExplicitAtlas law U tests).vertex (P.parameterVertex p)) (P.parameterSort p))
      (fun r => ((A.originalExplicitAtlas law U tests).core r).parameterOn
        ((A.originalExplicitAtlas law U tests).carrier r) ((A.originalExplicitAtlas law U tests).frame r) p) := by
  have read := funext fun r => A.originalExplicitAtlas_parameter law U tests r p
  exact @Eq.mpr _ _ (congrArg (ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
        ((A.originalExplicitAtlas law U tests).vertex (P.parameterVertex p)) (P.parameterSort p))) read)
    (A.originalFramedAtlas_parameter_compatible law U tests p)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
