import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentFull
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentLift

/-! # Descent of both legs of Equation (8.1) -/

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
  [S.Full] [S.Faithful]

/-- Effective descent for the two legs suffices to reconstruct the pair
when all comparisons of their values descend uniquely. -/
theorem effective [R.IsEquivalence] [T.IsEquivalence] : (restrict e d).IsEquivalence where
  full := full e d
  faithful := faithful e d
  essSurj := ⟨fun X =>
    let L := recover e d X (choose R X.fst) (choose T X.snd)
    ⟨L.obj, ⟨L.localIso⟩⟩⟩

/-- Use the given orders on the marked records and the allowed values. -/
def order (U : ∀ X, Lift R X) (P : ∀ Y, Lift T Y) (X : CategoricalPullback G J) :
    Lift (restrict e d) X :=
  recover e d X (U X.fst) (P X.snd)

end SHIGURE.EvaluatedDescent
