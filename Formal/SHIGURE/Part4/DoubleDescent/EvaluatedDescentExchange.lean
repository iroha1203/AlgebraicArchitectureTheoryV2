import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentEquivalence

/-! # Exchange on evaluated records in Theorem 10.8

## Implementation notes

The common comparison in the two-fiber product retains both components.
In particular its second projection is a comparison in the groupoid of
allowed values, which need not be discrete.
-/

noncomputable section
namespace SHIGURE.EvaluatedDescent
open CategoryTheory CategoryTheory.Limits ConstrainedChanges Reconstruction
universe u v w t i j k l m n p q
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {M : Type i} [Category.{j} M] {N : Type k} [Category.{l} N]
  {V : Type m} [Category.{n} V] {W : Type p} [Category.{q} W]
  {F : C ⥤ M} {G : D ⥤ N} {I : V ⥤ M} {J : W ⥤ N}
  {R : C ⥤ D} {S : M ⥤ N} {T : V ⥤ W}
  (e : R ⋙ G ≅ F ⋙ S) (d : T ⋙ J ≅ I ⋙ S)
  [S.Full] [S.Faithful] [R.Full] [R.Faithful] [T.Full] [T.Faithful]
  (U U' : ∀ X, Lift R X) (P P' : ∀ Y, Lift T Y)
attribute [local instance] full faithful

/-- Natural exchange for evaluated objects and all their comparisons. -/
def exchange :
    Reconstruction.functor (order e d U P) ≅ Reconstruction.functor (order e d U' P') :=
  comparison (order e d U P) (order e d U' P')

/-- The first component is exactly exchange on the marked record. -/
theorem record (X : CategoricalPullback G J) :
    ((exchange e d U U' P P').hom.app X).fst = (comparison U U').hom.app X.fst := by
  apply (U X.fst).xi_unique (U' X.fst)
  exact congrArg (fun f : (restrict e d).obj (order e d U P X).obj ⟶ X => f.fst)
    ((order e d U P X).xi_comm (order e d U' P' X))

/-- The second component is exactly exchange on the allowed value. -/
theorem value (X : CategoricalPullback G J) :
    ((exchange e d U U' P P').hom.app X).snd = (comparison P P').hom.app X.snd := by
  apply (P X.snd).xi_unique (P' X.snd)
  exact congrArg (fun f : (restrict e d).obj (order e d U P X).obj ⟶ X => f.snd)
    ((order e d U P X).xi_comm (order e d U' P' X))

/-- The two exchanges preserve the recovered evaluation isomorphism. -/
theorem commute (X : CategoricalPullback G J) :
    F.map ((comparison U U').hom.app X.fst) ≫ (order e d U' P' X).obj.iso.hom =
      (order e d U P X).obj.iso.hom ≫ I.map ((comparison P P').hom.app X.snd) := by
  rw [← record e d U U' P P' X, ← value e d U U' P P' X]
  exact ((exchange e d U U' P P').hom.app X).w

end SHIGURE.EvaluatedDescent
