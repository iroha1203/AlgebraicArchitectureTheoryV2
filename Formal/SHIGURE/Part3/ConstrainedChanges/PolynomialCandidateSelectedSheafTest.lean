import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafVertex

/-! # Native tests of supported sheaf vertices in Theorem 8.6

## Implementation notes

Use the same models as the finite polynomial diagram on each test.
The two changes of theory only retag the required equations.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    {X : Scheme.{u}} {v : P.shape.Vertex}
    (A : SheafPolynomialModel X (P.theory v) (P.rank v) (P.degree v).toSheaf)
    (Y : Scheme.{u}) (g : Y ⟶ X)

/-- Ambient test for Construction 7.5. Reading each tagged Law through its underlying name lets the
original sheaf model discharge the presentation requirements. -/
def ambientSheafTest : Model (diagramPresentation P v).theory :=
  ⟨A.str.toStructure Y g, fun l => A.holds Y g l.val⟩

/-- Restricted test for Construction 7.5. Identifying each selected equation with its Law lets the
restricted sheaf model certify the test in the selected theory. -/
def selectedSheafTest : Model (Selected.theory (U v)) :=
  ⟨(selectedSheafVertex P U A).str.toStructure Y g, fun l => by
    rw [← selectedEquation_toLaw (U v) l]
    exact (selectedSheafVertex P U A).holds Y g l⟩

/-- Theorem 8.6, step 5. Evaluation after sheaf restriction agrees with
native selection. This is the same endpoint used for the translated
primitive equations of both the matrix and sheaf descriptions. -/
theorem selectedSheafTest_eq :
    selectedSheafTest P U A Y g = ambientNativeModel (ambientSheafTest P A Y g) (U v) := by
  apply ObjectProperty.FullSubcategory.ext
  exact namedTest (S := P.theory v) (Selected.names (U v))
    (LocallyFreePolynomialModels.ofBounded A) Y g

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
