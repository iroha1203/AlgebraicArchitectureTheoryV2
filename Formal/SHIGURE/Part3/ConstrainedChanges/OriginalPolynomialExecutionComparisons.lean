import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialPathComparisons

/-! # Original comparison on the genuine Execution quotient -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Precomposition with the genuine quotient recovers the original path
diagram for the same record and every original path. -/
theorem originalPolynomialExecutionDiagram_precompose (D : SemanticDiagram P R) :
    CategoryTheory.Quotient.functor P.shape.NamedRelation ⋙
        originalPolynomialExecutionDiagram P D =
      ordinaryPolynomialPathDiagram P D.toNaturalDiagramData :=
  CategoryTheory.Quotient.lift_spec P.shape.NamedRelation
    (ordinaryPolynomialPathDiagram P D.toNaturalDiagramData) (by
      intro a b f g related
      cases related with
      | named r => exact originalPolynomialPathRelation P D r)

/-- The original whole comparison between the quotient diagrams, read
before taking the quotient of their source category. -/
def originalPolynomialExecutionComparison_precompose {D E : SemanticDiagram P R}
    (a : D ⟶ E) :
    CategoryTheory.Quotient.functor P.shape.NamedRelation ⋙
        originalPolynomialExecutionDiagram P D ≅
      CategoryTheory.Quotient.functor P.shape.NamedRelation ⋙
        originalPolynomialExecutionDiagram P E :=
  eqToIso (originalPolynomialExecutionDiagram_precompose P D) ≪≫
    originalPolynomialPathComparison P a ≪≫
      (eqToIso (originalPolynomialExecutionDiagram_precompose P E)).symm

/-- Descend every original comparison through the same named-relation
quotient as its two independently generated actual diagrams. -/
def originalPolynomialExecutionComparison {D E : SemanticDiagram P R} (a : D ⟶ E) :
    originalPolynomialExecutionDiagram P D ≅ originalPolynomialExecutionDiagram P E :=
  CategoryTheory.Quotient.natIsoLift P.shape.NamedRelation
    (originalPolynomialExecutionComparison_precompose P a)

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end
