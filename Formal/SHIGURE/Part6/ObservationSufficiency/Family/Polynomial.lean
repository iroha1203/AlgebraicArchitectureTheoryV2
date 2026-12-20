import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramNormalForms
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # All polynomial parameters and comparisons of a conditional fiber

Section 20.3 uses Theorem 8.6 before passing to completions. At each fixed
translation index, the actual finite diagram and its full comparison words
can therefore be used in the fiber of Construction 20.5.

## Implementation notes

We read the underlying diagram of each solution in the two pullbacks of
Construction 8.8. Quotation recovers it by equality, so the original mark
and value still apply. We first change the endpoints
of a comparison abstractly. This keeps type transport independent of
the concrete arithmetic syntax and the presentation of word relations.
-/

universe u v w r

noncomputable section
namespace SHIGURE.SolutionFamily.Polynomial

open CategoryTheory CategoryTheory.Limits ConstrainedChanges
  PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k} {M : Type v} [Category.{w} M] {E : Type r}

/-- Quoting the extracted coefficients evaluates back to the native
diagram, including its shared occurrences. -/
theorem recover (D : SemanticDiagram P R) :
    (wholeDiagramEvaluation P).obj (wholeDiagramSyntaxObject P D.toCandidate) = D :=
  wholeDiagramSyntaxObject_toCandidate P D

/-- The quotation also gives every native comparison between the
extracted candidates. The comparison is the full shared matrix word. -/
theorem recover_comparisons
    (x y : SyntaxGroupoid (wholeDiagramPresentation P (R := R))) :
    Function.Bijective (fun f : x ⟶ y => (wholeDiagramEvaluation P).map f) :=
  (wholeDiagramNativeHomEquiv P x y).bijective


/-- With both endpoints supplied by extraction, fullness recovers the
actual comparison. The equalities keep track of its source and target. -/
private theorem reach {X Y : Type*} [Category X] [Category Y] (L : X ⥤ Y)
    (obj : ∀ y, ∃ x, L.obj x = y) (hom : ∀ x y, Function.Bijective
      (fun f : x ⟶ y => L.map f)) {a b : Y} (g : a ⟶ b) :
    ∃ (x y : X) (f : x ⟶ y), L.obj x = a ∧ L.obj y = b ∧ HEq (L.map f) g := by
  obtain ⟨x, rfl⟩ := obj a
  obtain ⟨y, rfl⟩ := obj b
  obtain ⟨f, rfl⟩ := (hom x y).surjective g
  exact ⟨x, y, f, rfl, rfl, HEq.rfl⟩

variable (F : SemanticDiagram P R ⥤ M) (a : M)
  (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E)

/-- Each comparison of completed solutions has an underlying word in the
actual syntax of Theorem 8.6, with the original diagram at both endpoints. -/
theorem generated {x y : EvaluatedFiber evaluation V} (g : x ⟶ y) :
    ∃ (s t : SyntaxGroupoid (wholeDiagramPresentation P (R := R))) (f : s ⟶ t),
      (wholeDiagramEvaluation P).obj s = x.fst.fst ∧
      (wholeDiagramEvaluation P).obj t = y.fst.fst ∧
      HEq ((wholeDiagramEvaluation P).map f) g.fst.fst :=
  reach (wholeDiagramEvaluation P) (fun D => ⟨_, recover D⟩)
    recover_comparisons g.fst.fst

end SHIGURE.SolutionFamily.Polynomial
