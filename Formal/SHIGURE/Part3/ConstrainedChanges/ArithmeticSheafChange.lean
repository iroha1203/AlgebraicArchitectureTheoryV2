import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSyntaxSheaf

/-! # The original independent locus in each fiber over the coefficient base

## Implementation notes

Read the specified scalar labels and values at the same coefficient
object. This aligns the fiber of the coherent action with the whole
independent groupoid, avoiding any change of translation index.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "C" => fun i => compile (L i)

/-- Forget the additional equations when reading the labels, retaining
each actual scalar section in Definition 8.5. -/
def declarations (a : CoefficientBase C) (i : I) :
    OriginalExtraCoordinates (P i) a.1.unop :=
  ⟨(a.2 i).labels, (a.2 i).value⟩

/-- The arithmetic evaluation reads the original independent locus directly
from the component of the coherent family at the given coefficient object. -/
def fiberRead (a : CoefficientBase C) :
    letI := independentLawfulGroupoid J a.1.unop
    (coefficientLocusFamily (index L J)).obj ⟨a⟩ ≌
      (sheafLocus L J (declarations L a)).FullSubcategory := by
  letI := independentLawfulGroupoid J a.1.unop
  letI := independentLawfulGroupoid (index L J) a.1.unop
  exact markedSheafEquivalence L J (declarations L a)

/-- The component of the coherent evaluation reads every word in
the prescribed original fiber, including arrows across translations. -/
def sheafComponent (a : CoefficientBase C) :
    letI := independentLawfulGroupoid J a.1.unop
    (framedSyntaxFamily (index L J)).obj ⟨a⟩ ≌
      (sheafLocus L J (declarations L a)).FullSubcategory := by
  letI := independentLawfulGroupoid J a.1.unop
  letI := framedSyntaxEvaluation_equivalence (index L J) a
  exact ((framedSyntaxEvaluation (index L J)).app a).asEquivalence.trans (fiberRead L J a)

/-- The coefficient square commutes on all words, with the original
inverse records and marked comparisons on the target side. -/
def fiberRead_change {a b : CoefficientBase C} (f : a ⟶ b) :
    letI := independentLawfulGroupoid J b.1.unop
    (((framedSyntaxFamily (index L J)).map f.toLoc).toFunctor ⋙
      (framedSyntaxEvaluation (index L J)).app b) ⋙ (fiberRead L J b).functor ≅
    ((framedSyntaxEvaluation (index L J)).app a ⋙
      ((coefficientLocusFamily (index L J)).map f.toLoc).toFunctor) ⋙
        (fiberRead L J b).functor := by
  letI := independentLawfulGroupoid J b.1.unop
  exact Functor.isoWhiskerRight ((framedSyntaxEvaluation (index L J)).naturality f)
    (fiberRead L J b).functor

end SHIGURE.ConstrainedChanges.DiagramLaws
