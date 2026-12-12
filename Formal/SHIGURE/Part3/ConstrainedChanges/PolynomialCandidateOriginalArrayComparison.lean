import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayEvaluation

/-! # Comparing the two global marked constructions

## Implementation notes

The recovered native data include the C2 vertex transitions and the
retained columns. Aligning them with the given data compares the
candidate evaluation directly with the original marked descent.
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

/-- This object comparison in Theorem 8.6 uses the atlas inverse law and the recovery of each
fixed name.
The actual matrix evaluation gives the same global marked diagram
as direct descent of the originally supplied native charts. -/
theorem evaluateOriginalArrays_eq :
    A.evaluateOriginalArrays law U tests = A.regluedDiagram law U tests :=
  FramedNativeAtlas.gluedDiagram_congr (U := U) (T := T)
    (A.originalExplicitAtlas law U tests).toFramedNative
    ((A.originalExplicitAtlas law U tests).matrix_iff_native_laws.mp (A.originalExplicitAtlas_overlap law U tests))
    (A.originalExplicitAtlas law U tests).toFramedNative_shared
    (fun r f => ((A.originalExplicitAtlas law U tests).fixedIdentificationEquiv T r f).symm
      (A.originalFixedArrays law U tests r f))
    (A.originalFixedArrays_compatible law U tests) (A.originalArrays_sharedCompatible law U tests)
    (A.originalColumns_compatible law U tests)
    (A.originalFramedAtlas law U tests)
    (A.actualHomAtlas_laws (affineAtlasCover U) law) (A.originalFramedAtlas_shared law U tests)
    (fun r => A.affineFixedMark (OriginalAffineTest.toFramedAffineChart A (tests r)))
    (A.originalFramedAtlas_fixedCompatible law U tests) (A.originalFramedAtlas_sharedCompatible law U tests)
    (A.originalFramedAtlas_parameter_compatible law U tests)
    ((A.originalFramedAtlas law U tests).toExplicit_toFramedNative (A.originalFramedAtlas_shared law U tests))
    (heq_of_eq (A.originalFixedArrays_recovered law U tests))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
