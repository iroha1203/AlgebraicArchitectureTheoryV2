import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectFramed
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSheafRestriction

/-! # Restrict after removing unsupported arithmetic Laws

## Implementation notes

The input family need only support the chosen Laws. Paste the two
natural isomorphisms, retaining all original comparisons throughout.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution


open PolynomialSupportedTerminals

/-- Paste two evaluation squares with a common middle functor. -/
private def paste {A B C D E F : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* F] {a : A ⥤ B} {b : B ⥤ C}
    {c : A ⥤ D} {m : B ⥤ E} {e : C ⥤ F} {f : D ⥤ E} {g : E ⥤ F}
    (x : a ⋙ m ≅ c ⋙ f) (y : b ⋙ e ≅ m ⋙ g) :
    (a ⋙ b) ⋙ e ≅ c ⋙ f ⋙ g :=
  Functor.isoWhiskerLeft a y ≪≫ Functor.isoWhiskerRight x g

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)
  (K : ∀ i v, Set ((L i).Name v))
  {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (B : ∀ i, ((L i).select (K i)).Restriction (U i)) (A : IndexedContextInput P S same J U)

/-- Theorem 8.6 for all local words and arrows. First remove names,
then discard declarations, proving support only for the retained names. -/
def selectedRestrictionSquare :=
  paste (selectFramedSquare L J d K)
    (sheafRestrictionSquare (fun i => (L i).select (K i)) J d B A)

end SHIGURE.ConstrainedChanges.DiagramLaws
