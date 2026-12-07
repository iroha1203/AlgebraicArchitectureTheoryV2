import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialGeneratorFamilies
import Mathlib.CategoryTheory.Functor.Category

section

/-! # Free paths on the original polynomial generator family

Mathlib's free-path extension and flip supply functoriality in the
original semantic records and naturality on their entire path category.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Extend every original ordinary H to free paths, while keeping the
whole comparisons functorial in the original semantic records. -/
def polynomialOriginalPathFamily : SemanticDiagram P R ⥤
    (Paths P.shape.Vertex ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) :=
  (Paths.lift (polynomialVertexGeneratorFamily P)).flip

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Identification with the original polynomial path reader

The identification first compares the original objects and ordinary H
as prefunctor data, then uses the free-path evaluation theorem.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Evaluating the original generator family on a semantic record
retains that record's original model and ordinary H at every generator. -/
private theorem polynomialVertexGeneratorFamily_original (D : SemanticDiagram P R) :
    ({ obj := fun v => ((polynomialVertexGeneratorFamily P).obj v).obj D
       map := fun {_ _} e => ((polynomialVertexGeneratorFamily P).map e).app D } :
      P.shape.Vertex ⥤q TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) =
    ({ obj := PolynomialTotalTerminals.diagramTotalModel D
       map := fun {_ _} e => PolynomialTotalTerminals.diagramTotalChange D ⟨_, _, e⟩ } :
      P.shape.Vertex ⥤q TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) := rfl

/-- The functorial whole-comparison construction uses the same original
path reader as the accepted named-relation and Execution construction. -/
theorem polynomialOriginalPathFamily_original (D : SemanticDiagram P R) :
    (polynomialOriginalPathFamily P).obj D =
      ordinaryPolynomialPathDiagram P D.toNaturalDiagramData :=
  (pathsLift_flip_object (polynomialVertexGeneratorFamily P) D).trans
    ((congrArg (fun data : P.shape.Vertex ⥤q
      TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R) => Paths.lift data)
        (polynomialVertexGeneratorFamily_original P D)).trans
      (semanticPolynomialPathDiagram_original P D))

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end

section

/-! # Original polynomial path comparisons

The flip's mapIso gives the comparison on every ordinary path.
Its source and target are returned to the accepted original reader.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- Read each original whole comparison on the original ordinary path
diagrams, using the actual functorial comparison on the same paths. -/
def originalPolynomialPathComparison {D E : SemanticDiagram P R} (a : D ⟶ E) :
    ordinaryPolynomialPathDiagram P D.toNaturalDiagramData ≅
      ordinaryPolynomialPathDiagram P E.toNaturalDiagramData :=
  (eqToIso (polynomialOriginalPathFamily_original P D)).symm ≪≫
    (polynomialOriginalPathFamily P).mapIso (asIso a) ≪≫
      eqToIso (polynomialOriginalPathFamily_original P E)

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

end
