import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexTransport
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportComparisonPasting

/-! # Ordinal naturality of a comparison of evaluated path transports

## Implementation notes

Fully faithful evaluation reflects the two pasted routes. This uses the
existing nerve equality and retains its component at every selected vertex.
-/

universe u v w z a b c d

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory EvaluatedTransport

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  {X : ℕ → Type a} [∀ n, Category.{b} (X n)]
  {Y : ℕ → Type c} [∀ n, Category.{d} (Y n)]
  (E : ∀ n, X n ≌ ChangeNerveGroupoid C n) (E' : ∀ n, Y n ≌ ChangeNerveGroupoid D n)
  {F G : C ⥤ D} (comparison : F ≅ G) (L R : ∀ n, X n ⥤ Y n)
  (left : ∀ n, L n ⋙ (E' n).functor ≅ (E n).functor ⋙ changeNerveMap F n)
  (right : ∀ n, R n ⋙ (E' n).functor ≅ (E n).functor ⋙ changeNerveMap G n)

/-- The original semantic comparison lifts to the actual raw transport routes. -/
def evaluatedTransportComparison (n : ℕ) : L n ≅ R n :=
  lift (Functor.FullyFaithful.ofFullyFaithful (E' n).functor)
    (left n) (right n) (changeNerveMapIso comparison n)

/-- The two ways to reindex a comparison between the same evaluated routes. -/
def EvaluatedTransportComparisonSimplexLaw (lifted : ∀ n, L n ≅ R n)
    {m n : SimplexCategory} (θ : m ⟶ n) : Prop :=
  evaluatedSimplexMap_naturality E E' F L left θ ≪≫
      Functor.isoWhiskerRight (lifted n.len) (evaluatedSimplexMap E' θ) =
    Functor.isoWhiskerLeft (evaluatedSimplexMap E θ) (lifted m.len) ≪≫
      evaluatedSimplexMap_naturality E E' G R right θ

/-- Reindexing commutes with the entire lifted comparison between the two routes. -/
theorem evaluatedTransportComparison_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedTransportComparisonSimplexLaw E E' L R left right
      (evaluatedTransportComparison E E' comparison L R left right) θ := by
  let source := evaluatedSimplexMap_evaluation E θ
  let target := evaluatedSimplexMap_evaluation E' θ
  let atSource := Functor.FullyFaithful.ofFullyFaithful (E' n.len).functor
  let atTarget := Functor.FullyFaithful.ofFullyFaithful (E' m.len).functor
  change lift atTarget (paste source (left m.len)) (paste (left n.len) target)
      (eqToIso (changeNerveMap_simplex F θ).symm) ≪≫
        Functor.isoWhiskerRight
          (lift atSource (left n.len) (right n.len) (changeNerveMapIso comparison n.len))
          (evaluatedSimplexMap E' θ) =
      Functor.isoWhiskerLeft (evaluatedSimplexMap E θ)
          (lift atTarget (left m.len) (right m.len) (changeNerveMapIso comparison m.len)) ≪≫
        lift atTarget (paste source (right m.len)) (paste (right n.len) target)
          (eqToIso (changeNerveMap_simplex G θ).symm)
  rw [lift_whiskerRight atSource (left n.len) (right n.len)
      (changeNerveMapIso comparison n.len) atTarget target,
    lift_whiskerLeft atTarget (left m.len) (right m.len) (changeNerveMapIso comparison m.len) source,
    lift_trans atTarget (paste source (left m.len)) (paste (left n.len) target),
    lift_trans atTarget (paste source (left m.len)) (paste source (right m.len))]
  have sourceReindex : eqToIso (changeNerveMap_simplex F θ).symm =
    Iso.refl (changeNerveSimplexMap C θ ⋙ changeNerveMap F m.len) := rfl
  have targetReindex : eqToIso (changeNerveMap_simplex G θ).symm =
    Iso.refl (changeNerveSimplexMap C θ ⋙ changeNerveMap G m.len) := rfl
  rw [sourceReindex, targetReindex, Iso.refl_trans, Iso.trans_refl]
  exact congrArg (fun χ => lift atTarget (paste source (left m.len))
    (paste (right n.len) target) χ) (changeNerveMapIso_simplex comparison θ)

end SHIGURE.SemanticChanges
