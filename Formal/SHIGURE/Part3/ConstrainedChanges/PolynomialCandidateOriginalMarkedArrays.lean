import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocallyMarkedAtlasEquiv

/-! # Applying the marked equivalence to the independent original diagram

## Implementation notes

A presentation satisfying Definition 8.5 gives actual candidate
arrays on the same cover. The evaluation of these arrays has the
original execution and each original identification. The test of
validity here is the one on the independently supplied diagram.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))
    (fixed : OriginalExtraCoordinates P T)
    (valid : ∀ r, A.HasOriginalExtrasOn fixed (tests r))

/-- Read a valid family directly as a point in the domain of the
local marked equivalence, without supplying candidate-side data. -/
def originalMarkedArrays :
    Σ D : {D : ExplicitAffineAtlas P U // ∀ e s, D.matrixOverlap e s},
      ∀ r, D.val.chartFixedArrays T r × D.val.prescribedRecord fixed r := by
  have h := (A.originalExplicitAtlas_valid_iff law U tests fixed).mp valid
  exact ⟨⟨A.originalExplicitAtlas law U tests, A.originalExplicitAtlas_overlap law U tests⟩,
    fun r => ⟨A.affineFixedIdentificationMatrices (OriginalAffineTest.toFramedAffineChart A (tests r)),
      Classical.choice h.2 r, h.1 r⟩⟩

/-- The image recovers the full framed data including the retained
sections, actual mixed edges and C2 transition data. -/
theorem originalMarkedArrays_framed :
    ((locallyMarkedAtlasEquiv fixed U (A.originalMarkedArrays law U tests fixed valid)).1.val.val) =
      A.originalFramedAtlas law U tests :=
  (A.originalFramedAtlas law U tests).toExplicit_toFramedNative
    (A.originalFramedAtlas_shared law U tests)

/-- The fixed block of the image is the original pulled endpoint iso. -/
theorem originalMarkedArrays_fixed (r : U.I₀) (f : P.FixedBlock) :
    ((locallyMarkedAtlasEquiv fixed U (A.originalMarkedArrays law U tests fixed valid)).2 r).1 f =
      A.affineFixedMark (OriginalAffineTest.toFramedAffineChart A (tests r)) f :=
  A.originalExplicitAtlas_fixedMark law U tests r f

/-- The native descent of this image acts on the full original quotient. -/
def originalMarkedArrays_executionIso :
    let B := (locallyMarkedAtlasEquiv fixed U (A.originalMarkedArrays law U tests fixed valid)).1
    B.val.val.native.descendedDiagram B.property ≅ A.originalExecution law :=
  A.originalExplicitAtlas_executionIso law U tests

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
