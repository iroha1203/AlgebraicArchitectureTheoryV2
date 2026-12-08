import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartEndpoints

/-!
# Separate fixed-identification matrices in independent ambient frames

## Implementation notes

Use a separate GL per named fixed reduct in the actual prescribed source frame and the shared
ambient chart frame. Using the source frame itself as the ambient frame would impose
simultaneous equality for independent names.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (c : A.FramedAffineChart)
    (f : P.FixedBlock)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- Pull back the actual prescribed source model of the named fixed block to this chart. -/
private noncomputable abbrev sourceModel := (originalFixedSource P T f).pullback (c.map)
/-- Use the prescribed frame of the same fixed source, pulled back to this chart. -/
private noncomputable abbrev sourceFrame (s : (P.fixedSignature f).SortType) :=
  pullFreeFrame (c.map) (originalFixedFrame (P := P) (T := T) f s)

/-- Each fixed block has its own full preserving GL family in its prescribed
source frames and the one ambient chart frame. The matrix equations are
the primitive-preservation conditions for that original fixed identification. -/
noncomputable def affineFixedIdentificationEquiv :=
  PolynomialCandidateChartEndpoints.basisEquiv (R := c.ring)
    (S := (P.fixedSignature f).emptyTheory) (T := P.theory (P.fixedVertex f))
    (m := P.fixedRank f) (n := P.rank (P.fixedVertex f))
    (PolynomialCandidateOriginalFixed.degree (P.fixedData f)) (P.degree (P.fixedVertex f))
    (sourceModel A c f) (A.affinePulledModel c (P.fixedVertex f))
    (sourceFrame A c f) (c.frame (P.fixedVertex f))
    ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f))) (P.fixedRanks f)

/-- Read the prescribed original fixed identification independently for each
named block, using the same ambient frame that reads all model coefficients. -/
noncomputable def affineFixedIdentificationMatrices :=
  A.affineFixedIdentificationEquiv c f (A.affineFixedMark c f)

/-- Reconstruction recovers both arrows and all primitive preservation of the
whole independently given fixed identification. -/
theorem affineFixedIdentification_recovers :
    (A.affineFixedIdentificationEquiv c f).symm (A.affineFixedIdentificationMatrices c f) =
      A.affineFixedMark c f :=
  (A.affineFixedIdentificationEquiv c f).symm_apply_apply (A.affineFixedMark c f)

/-- The two explicit coordinate matrices of each original fixed sort
satisfy both inverse products over the actual chart coefficient ring. -/
theorem affineFixedIdentification_inverse_products (s : (P.fixedSignature f).SortType) :
    let G := (A.affineFixedIdentificationMatrices c f).matrices s
    (G⁻¹).val * G.val = 1 ∧ G.val * (G⁻¹).val = 1 := by
  let G := (A.affineFixedIdentificationMatrices c f).matrices s
  constructor
  · change (G⁻¹ * G).val = 1
    simp
  · change (G * G⁻¹).val = 1
    simp

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
