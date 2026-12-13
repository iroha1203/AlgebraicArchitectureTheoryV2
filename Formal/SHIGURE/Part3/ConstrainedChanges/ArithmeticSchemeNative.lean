import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramNativeRestriction
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalCandidates

/-! # A common readout for the two presentations in Corollary 8.9

## Implementation notes

Read the actual edge from native model data before specializing to
the presentation. Both presentations use this same comparison square.
-/

universe u w z
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons

open CategoryTheory SemanticChanges.CompletionCandidates SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R] {I : Type u} [Groupoid.{u} I]
  {Q : FiniteDiagramPresentation.{u}} {T : TheoryIndex (I := I) Q}
  {O : I → Type w} {A : I → Type z}
  (N : NativeData (R := R) T O) (f : ∀ i, A i → O i)

/-- Read the chosen edge and its full vertex comparison square. -/
def NativeData.edgeReadout (edge : Q.Edge) :
    letI := groupoid T N
    (Σ i, O i) ⥤
      ChangeGroupoid (TotalCategory (polynomialTotalSemantics R)) := by
  letI := groupoid T N
  exact {
    obj := fun D => change _ (N.edge D.1 D.2 edge)
    map := fun γ =>
      ⟨Arrow.isoMk (γ.vertexIso edge.1) (γ.vertexIso edge.2.1) (γ.square edge)⟩
    map_id := fun D => by
      apply Core.hom_ext
      apply Arrow.hom_ext <;> rfl
    map_comp := fun γ δ => by
      apply Core.hom_ext
      apply Arrow.hom_ext <;> rfl }

/-- Reading after restriction gives exactly the same edge functor. -/
theorem NativeData.readObjects_edge (B : (Σ i, O i) → Prop)
    (p : ∀ D, B (restrictObject f D)) (edge : Q.Edge) :
    letI := groupoid T N
    letI := groupoid T (N.restrictObjects f)
    N.readObjects f B p ⋙ (N.selected B).ι ⋙ N.edgeReadout edge =
      (N.restrictObjects f).edgeReadout edge := by
  letI := groupoid T N
  letI := groupoid T (N.restrictObjects f)
  rfl

end SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons
