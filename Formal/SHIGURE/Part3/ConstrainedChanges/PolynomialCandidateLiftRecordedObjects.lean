import Mathlib.CategoryTheory.Equivalence

/-! # Transport along evaluation with specified objects

## Implementation notes

In Theorem 8.6 the pulled chart must be the specified refinement
of the source arrays. Full faithfulness determines its arrow map
once the comparisons to the semantic pullbacks have been built.
-/

universe u v w a b c
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {A : Type u} {B : Type v} {C : Type w} [Category.{a} A] [Category.{b} B] [Category.{c} C]
    (E : B ≌ C) (F : A ⥤ C) (X : A → B) (e : ∀ D, E.functor.obj (X D) ≅ F.obj D)

/-- The coefficient action in Theorem 8.6, with chosen local
presentations and all arrows recovered by full faithfulness. -/
def liftRecordedObjects : A ⥤ B where
  obj := X
  map {D D'} f := E.functor.preimage ((e D).hom ≫ F.map f ≫ (e D').inv)
  map_id D := by
    apply E.functor.map_injective
    simp
  map_comp f g := by
    apply E.functor.map_injective
    simp

/-- Evaluation of the specific presentations in Theorem 8.6
commutes with the transported action on every comparison. -/
def liftRecordedObjectsIso : liftRecordedObjects E F X e ⋙ E.functor ≅ F :=
  NatIso.ofComponents e (fun {D D'} f => by
    change E.functor.map (E.functor.preimage ((e D).hom ≫ F.map f ≫ (e D').inv)) ≫
      (e D').hom = (e D).hom ≫ F.map f
    simp)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
