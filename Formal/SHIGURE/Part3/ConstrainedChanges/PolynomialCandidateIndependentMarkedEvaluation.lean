import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution

/-! # Evaluating independent atlas presentations uses the very same native marked arrows -/

universe u v w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))} {C : I → Type v} {O : I → Type w}
    (J : OriginalDiagramIndex P S same)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
    (evaluate : ∀ i, C i → O i)

private abbrev source := independentMarkedGroupoid J (fun i c => read i (evaluate i c))
private abbrev target := independentMarkedGroupoid J read

/-- Evaluation of the presentation retains the same original index and
whole named comparison. Every compared mark is read from the same value. -/
def independentMarkedEvaluation :
    @CategoryTheory.Functor (Σ i, C i) (source J read evaluate).toCategory
      (Σ i, O i) (target J read).toCategory := by
  letI := (source J read evaluate).toCategory
  letI := (target J read).toCategory
  exact
    { obj := fun c => ⟨c.1, evaluate c.1 c.2⟩
      map := fun f => ⟨⟨f.val.index, f.val.whole, f.val.vertex_base⟩, f.property⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

/-- Evaluation has every native original Hom between its resulting objects. -/
def independentMarkedEvaluationFullyFaithful :
    @CategoryTheory.Functor.FullyFaithful (Σ i, C i) (source J read evaluate).toCategory
      (Σ i, O i) (target J read).toCategory (independentMarkedEvaluation J read evaluate) := by
  letI := (source J read evaluate).toCategory
  letI := (target J read).toCategory
  exact
    { preimage := fun f => ⟨⟨f.val.index, f.val.whole, f.val.vertex_base⟩, f.property⟩
      map_preimage := fun f => by cases f; rfl
      preimage_map := fun f => by cases f; rfl }

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
