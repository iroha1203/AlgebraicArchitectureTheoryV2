import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedEffectiveExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFramedFixedGlue
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFramedParameterGlue
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedFrameDescent

/-! # Applying marked descent to the original affine tests

## Implementation notes

Theorem 8.6 starts from independent data on the base. No compatibility
of the marks is assumed in this direction. The original fixed, shared
and parameter maps imply the three descent squares on the chosen cover.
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

/-- The diagram on the C2 descended carriers reconstructed from the
actual affine tests, retaining every fixed name and parameter. -/
def regluedDiagram : IndependentMarkedDiagram P T :=
  (A.originalFramedAtlas law U tests).gluedDiagram (T := T) (U := U)
    (A.actualHomAtlas_laws (affineAtlasCover U) law) (A.originalFramedAtlas_shared law U tests)
    (fun r => A.affineFixedMark (OriginalAffineTest.toFramedAffineChart A (tests r)))
    (A.originalFramedAtlas_fixedCompatible law U tests)
    (A.originalFramedAtlas_sharedCompatible law U tests)
    (A.originalFramedAtlas_parameter_compatible law U tests)

/-- All original path equations survive this joint reconstruction. -/
theorem regluedDiagram_relations : (A.regluedDiagram law U tests).OriginalRelations :=
  (A.originalFramedAtlas law U tests).gluedDiagram_relations (T := T) (U := U)
    (A.actualHomAtlas_laws (affineAtlasCover U) law) (A.originalFramedAtlas_shared law U tests)
    (fun r => A.affineFixedMark (OriginalAffineTest.toFramedAffineChart A (tests r)))
    (A.originalFramedAtlas_fixedCompatible law U tests)
    (A.originalFramedAtlas_sharedCompatible law U tests)
    (A.originalFramedAtlas_parameter_compatible law U tests)

/-- The action of the reconstructed marked object is naturally isomorphic
to the whole action of the independent diagram. -/
def regluedDiagram_executionIso :
    (A.regluedDiagram law U tests).originalExecution (A.regluedDiagram_relations law U tests) ≅
      A.originalExecution law :=
  A.actualHomAtlas_executionIso (affineAtlasCover U) law

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
