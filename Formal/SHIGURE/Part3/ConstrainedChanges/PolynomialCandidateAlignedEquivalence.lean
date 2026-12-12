import Formal.SHIGURE.Part3.ConstrainedChanges.EquivalentFiberFamily

/-! # Aligning the universes of expressions and evaluated comparisons

## Implementation notes

In Theorem 8.6 quotation can have larger Hom types. Apply
both canonical equivalences to the original component.
-/

universe b h v u j i
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Theorem 8.6. The universe-aligned strong transformation
retains equivalences on the individual fibers. -/
theorem alignedEvaluationEquivalence {B : Type b} [Category.{h} B]
    {F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}}
    {G : Pseudofunctor (LocallyDiscrete B) Cat.{j,i}}
    (α : FamilyComparison F G) (a : B) (e : (α.app a).IsEquivalence) :
    (α.asSmallStrong.app ⟨a⟩).toFunctor.IsEquivalence := by
  let s : (F.obj ⟨a⟩) ≌ AsSmall.{max i j} (F.obj ⟨a⟩) := AsSmall.equiv
  let t : (G.obj ⟨a⟩) ≌ AsSmall.{max u v} (G.obj ⟨a⟩) := AsSmall.equiv
  exact inferInstanceAs ((s.inverse ⋙ α.app a) ⋙ t.functor).IsEquivalence

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
