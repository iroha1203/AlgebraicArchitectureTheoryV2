import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedPullbackFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbe

/-! # Coefficients act between the full original independent marked groupoids

## Implementation notes

The coefficient action in Theorem 8.6 has the full groupoid of independent
diagrams of Definition 8.5 over the new base as its target. The intermediate
`pullbackIndependentMarkedFunctor` still indexes its objects by diagrams over
`T`. Stopping there would leave only those labels available in the target.
`asOriginalIndependentFunctor` evaluates the pulled readings in the groupoid
of all lawful diagrams over `U`, retaining the index and the whole comparison.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)

/-- For Theorem 8.6, evaluate indexed lawful diagrams in the full target groupoid while retaining
their marked comparisons. -/
private def asOriginalIndependentFunctor {O : I → Type w}
    (read : ∀ i, O i → IndependentLawfulObjects (P := P) U i) :
    @CategoryTheory.Functor (Σ i, O i) (independentMarkedGroupoid J read).toCategory
      (Σ i, IndependentLawfulObjects (P := P) U i) (independentLawfulGroupoid J U).toCategory :=
  @CategoryTheory.Functor.mk (Σ i, O i) (independentMarkedGroupoid J read).toCategory
    (Σ i, IndependentLawfulObjects (P := P) U i) (independentLawfulGroupoid J U).toCategory
    (fun D => ⟨D.1, read D.1 D.2⟩)
    (fun {_ _} c => ⟨⟨c.val.index, c.val.whole, c.val.vertex_base⟩, c.property⟩)
    (fun _ => rfl) (fun {_ _ _} _ _ => rfl)

/-- Coefficient action for Theorem 8.6 on the independent marked diagrams of
Definition 8.5. For the given diagram index and any map over the base, use
the original lawful objects themselves as labels, then send each label to
its pulled diagram in the full target groupoid by `asOriginalIndependentFunctor`. -/
def originalIndependentPullback (f : U ⟶ T) :
    @CategoryTheory.Functor (Σ i, IndependentLawfulObjects (P := P) T i)
      (independentLawfulGroupoid J T).toCategory
      (Σ i, IndependentLawfulObjects (P := P) U i)
      (independentLawfulGroupoid J U).toCategory := by
  let pulled := pullbackIndependentData f (readIndependentLawfulObjects (P := P) T)
  exact @CategoryTheory.Functor.comp
    (Σ i, IndependentLawfulObjects (P := P) T i) (independentLawfulGroupoid J T).toCategory
    (Σ i, IndependentLawfulObjects (P := P) T i) (independentMarkedGroupoid J pulled).toCategory
    (Σ i, IndependentLawfulObjects (P := P) U i) (independentLawfulGroupoid J U).toCategory
    (pullbackIndependentMarkedFunctor J f (readIndependentLawfulObjects (P := P) T))
    (asOriginalIndependentFunctor J pulled)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
