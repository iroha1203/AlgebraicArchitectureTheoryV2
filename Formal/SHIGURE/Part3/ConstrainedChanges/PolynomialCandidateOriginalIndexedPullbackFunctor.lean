import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedPullbackFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbe

/-! # Coefficients act between the full original independent marked groupoids -/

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

private def asOriginalIndependentFunctor {O : I → Type w}
    (read : ∀ i, O i → IndependentLawfulObjects (P := P) U i) :
    @CategoryTheory.Functor (Σ i, O i) (independentMarkedGroupoid J read).toCategory
      (Σ i, IndependentLawfulObjects (P := P) U i) (independentLawfulGroupoid J U).toCategory :=
  @CategoryTheory.Functor.mk (Σ i, O i) (independentMarkedGroupoid J read).toCategory
    (Σ i, IndependentLawfulObjects (P := P) U i) (independentLawfulGroupoid J U).toCategory
    (fun D => ⟨D.1, read D.1 D.2⟩)
    (fun {_ _} c => ⟨⟨c.val.index, c.val.whole, c.val.vertex_base⟩, c.property⟩)
    (fun _ => rfl) (fun {_ _ _} _ _ => rfl)

/-- An arbitrary coefficient change sends each original complete marked
record to its actual pulled record, including all its original comparisons. -/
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
