import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRegluedColumn
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPinValues

/-! # Reading the whole comparison on a common shape

## Implementation notes

For the comparison step of Theorem 8.6 the theory indices and module
maps belong to the same execution isomorphism. Transport both by
the original shape identification.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateIndependent PolynomialIndexedOriginalDiagrams PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidatePointPairwise PolynomialCandidateNativePins
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {S : FiniteDiagramPresentation.{u}} (same : P.shape = S)
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- This comparison for Theorem 8.6 moves the counit from the original
path quotient to the shape specified in Definition 8.5. -/
def regluedAtShape :
    independentDiagramAtShape same (A.regluedDiagram law U tests) (A.regluedDiagram_relations law U tests) ≅
      independentDiagramAtShape same A law :=
  Functor.isoWhiskerLeft (PolynomialCandidateCommonShape.executionOfEq same.symm).functor
    (A.regluedDiagram_executionIso law U tests)

/-- For the index equation of Theorem 8.6, the counit compares the
same theory at a vertex, using only the given shape identification. -/
theorem regluedAtShape_base (v : S.Vertex) :
    ((regluedAtShape same A law U tests).hom.app ((Quotient.functor S.NamedRelation).obj v)).base ≫
      eqToHom (independentDiagramAtShape_vertexTheory same A law v) =
      eqToHom (independentDiagramAtShape_vertexTheory same (A.regluedDiagram law U tests)
        (A.regluedDiagram_relations law U tests) v) := by
  cases same
  change ((A.actualHomAtlas_executionIso (affineAtlasCover U) law).hom.app
    ((Quotient.functor P.shape.NamedRelation).obj v)).base ≫ 𝟙 _ = 𝟙 _
  rw [Category.comp_id]
  exact A.actualHomAtlas_executionIso_base_hom (affineAtlasCover U) law v

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
