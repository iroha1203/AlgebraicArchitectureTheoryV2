import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentCompletion

/-! # Vertexwise exchange with the fixed diagram in Theorem 10.8

## Implementation notes

Compare the marked reconstructions first. The equation on each
restricted vertex identifies that component with the unique comparison
of Theorem 10.6. In particular no independent automorphism of the
fixed diagram is inserted.
-/

noncomputable section
namespace SHIGURE.DiagramDescent
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J] {K : Type k} [Category.{l} K]
  (ι : K ⥤ J) (d : K ⥤ A) (R : A ⥤ B)
  [R.IsEquivalence] (U V : ∀ X, Lift R X)

attribute [local instance] completion

/-- A comparison descends vertex by vertex, with both vertex choices retained. -/
theorem descend_vertex {X Y : DiagramCompletion ι (d ⋙ R)} (f : X ⟶ Y) (j : J) :
    ((recover ι d R U X).descend (recover ι d R V Y) f).fst.iso.hom.app j =
      (U (X.fst.of.obj j)).descend (V (Y.fst.of.obj j)) (f.fst.iso.hom.app j) := by
  apply (U (X.fst.of.obj j)).unique (V (Y.fst.of.obj j))
  have h := (recover ι d R U X).comm (recover ι d R V Y) f
  exact congrArg (fun g : (diagramCompletionPostcompose ι d R).obj
    (recover ι d R U X).obj ⟶ Y => g.fst.iso.hom.app j) h

/-- Exchange on completions is natural for every comparison of local completions. -/
def exchange :
    Reconstruction.functor (recover ι d R U) ≅ Reconstruction.functor (recover ι d R V) :=
  comparison (recover ι d R U) (recover ι d R V)

/-- Every vertex recovers the original comparison of the two orders. -/
theorem vertex (X : DiagramCompletion ι (d ⋙ R)) (j : J) :
    ((exchange ι d R U V).hom.app X).fst.iso.hom.app j =
      (comparison U V).hom.app (X.fst.of.obj j) := by
  apply (U (X.fst.of.obj j)).xi_unique (V (X.fst.of.obj j))
  have h := (recover ι d R U X).xi_comm (recover ι d R V X)
  exact congrArg (fun f : (diagramCompletionPostcompose ι d R).obj
    (recover ι d R U X).obj ⟶ X => f.fst.iso.hom.app j) h

/-- On the fixed shape the exchange intertwines the full natural identifications. -/
theorem fixed (X : DiagramCompletion ι (d ⋙ R)) :
    Functor.isoWhiskerLeft ι ((exchange ι d R U V).hom.app X).fst.iso ≪≫
      fixedIdentification ι d (recover ι d R V X).obj =
        fixedIdentification ι d (recover ι d R U X).obj :=
  diagramCompletion_comparison ι d _

end SHIGURE.DiagramDescent
