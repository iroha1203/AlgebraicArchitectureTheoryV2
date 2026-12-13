import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedCrossChange

/-! # Selecting translated sheaf changes of Theorem 8.6

## Implementation notes

Specialize the same supported change as for comparisons between
translation indices to the two endpoints of one diagram generator.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

    {X : Scheme.{u}} {e : P.shape.Edge}
    {B : SheafPolynomialModel X (P.theory e.1) (P.rank e.1) (P.degree e.1).toSheaf}
    {C : SheafPolynomialModel X (P.theory e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf}
    (H : SheafPolynomialChange (P.interpretation e) B C)

/-- Edge lemma for Construction 7.5. Specializing preservation between presentations to a diagram
generator supplies its equations on the ambient sheaf tests. -/
theorem ambientSheafPreserves (Y : Scheme.{u}) (g : Y ⟶ X) :
    PrimitivePreserves (diagramRepresentative (P := P) e)
      (ambientSheafTest P B Y g) (ambientSheafTest P C Y g) (H.onSort.eval Y g) :=
  ambientCrossPreserves (P.interpretation e) H Y g

/-- Theorem 8.6, step 5. The retained components preserve all selected
replacement terms by closure under the original generator. This works
for rectangular sheaf maps of arbitrary rank. -/
theorem selectedSheafPreserves (Y : Scheme.{u}) (g : Y ⟶ X) :
    PrimitivePreserves (diagramSelectedEdge P U trees closed e)
      (selectedSheafTest P U B Y g) (selectedSheafTest P U C Y g)
      (fun s : Selected.SortName (U e.1) => H.onSort.eval Y g s.val) :=
  selectedCrossPreserves U U (P.interpretation e)
    (closed.representative (Quiver.Hom.toPath e.2.2)) H Y g

/-- Theorem 8.6, step 5. The selected equation generator takes the
actual sheaf change to one with the same retained module maps. -/
def selectedSheafEdge :
    SheafPolynomialChange (diagramSelectedEquationEdge P U trees closed e)
      (selectedSheafVertex P U B) (selectedSheafVertex P U C) :=
  selectedCrossChange U U (P.interpretation e)
    (closed.representative (Quiver.Hom.toPath e.2.2)) H

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
