import Formal.SHIGURE.Part4.DoubleDescent.InterchangeOrders
import Formal.SHIGURE.Part4.DoubleDescent.TransitionEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionLift

/-! # Reconstructing a double family in one of the two orders

## Implementation notes

I and J are respectively the chart and overlap categories after
horizontal descent. Only maps between the two prescribed restrictions
are needed in J. Thus the overlap comparison takes values in transitions
before imposing equations and needs only full faithfulness. No equivalence
with the double category is supplied.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]
universe a b i j l m
namespace Grid
variable {K : Grid C D E H}
  {P : ObjectProperty (Data K.p K.q)} {Q : ObjectProperty (Data K.r K.s)}
  {A : Type a} [Category.{b} A] {I : Type i} [Category.{j} I] {J : Type l} [Category.{m} J]

/-- Forget horizontal compatibility but retain all vertical maps. -/
def readFunctor (K : Grid C D E H) (P : ObjectProperty (Data K.p K.q)) :
    K.Rows P ⥤ Data K.r K.s where
  obj := K.read P
  map f := ⟨f.app.hom.app, congrArg Hom.app f.comm⟩

/-- Inputs for one order of Theorem 10.6, prior to any choice of reconstruction. -/
structure Stage (K : Grid C D E H) (P : ObjectProperty (Data K.p K.q))
    (Q : ObjectProperty (Data K.r K.s)) (A : Type a) [Category.{b} A]
    (I : Type i) [Category.{j} I] (J : Type l) [Category.{m} J] where
  /-- First vertical restriction on horizontally global charts. -/
  p : I ⥤ J
  /-- Second vertical restriction on horizontally global charts. -/
  q : I ⥤ J
  /-- Unit and triple tests on these two restrictions. -/
  test : ObjectProperty (Data p q)
  /-- Single vertical comparison. -/
  base : A ⥤ test.FullSubcategory
  /-- Single horizontal comparison on charts. -/
  chart : I ⥤ P.FullSubcategory
  /-- Horizontal comparison on overlaps. -/
  overlap : J ⥤ Data K.p' K.q'
  /-- The two natural comparisons between restrictions. -/
  square : Change p q (P.ι ⋙ K.left.apply) (P.ι ⋙ K.right.apply) chart overlap
  /-- Vertical equations are detected on the horizontal cover. -/
  detect : ∀ X, test X ↔ Q (K.read P (square.move X))
  /-- Vertical equations are invariant under isomorphism of transitions. -/
  transport : ∀ {X Y}, (X ≅ Y) → Q X → Q Y
  /-- Single descent for the vertical cover. -/
  baseEquiv : base.IsEquivalence
  /-- Single descent for the horizontal cover. -/
  chartEquiv : chart.IsEquivalence
  /-- Existence for all horizontal maps on overlaps. -/
  overlapFull : overlap.Full
  /-- Uniqueness for horizontal maps on overlaps. -/
  overlapFaithful : overlap.Faithful

namespace Stage
variable (S : K.Stage P Q A I J)

/-- The restriction on vertical descent data induced by horizontal comparison. -/
def refineCharts : S.test.FullSubcategory ⥤ K.Iterated P Q :=
  TensorLaws.restrict S.square.apply S.test (K.remaining P Q) S.detect

/-- Restore all horizontal objects and the vertical identification between them. -/
theorem refineCharts_isEquivalence : S.refineCharts.IsEquivalence := by
  letI := S.chartEquiv
  letI := S.overlapFull
  letI := S.overlapFaithful
  exact S.square.checked S.test (K.remaining P Q) S.detect
    (fun e => S.transport ((K.readFunctor P).mapIso e))

/-- The double comparison in the original order. -/
def restrict : A ⥤ K.Checked P Q :=
  S.base ⋙ S.refineCharts ⋙ (K.first P Q).inverse

/-- Effectiveness and recovery of all the maps follow from single descent. -/
theorem restrict_isEquivalence : S.restrict.IsEquivalence := by
  letI := S.baseEquiv
  letI := S.refineCharts_isEquivalence
  change (S.base ⋙ S.refineCharts ⋙ (K.first P Q).inverse).IsEquivalence
  infer_instance

/-- Choose the two preimages successively, carrying each identification forward. -/
def recover (X : K.Checked P Q) : Reconstruction.Lift S.restrict X := by
  letI := S.baseEquiv
  letI := S.refineCharts_isEquivalence
  let T := (K.first P Q).functor.obj X
  let Y := S.refineCharts.objPreimage T
  exact ⟨S.base.objPreimage Y, (K.first P Q).inverse.mapIso
    (S.refineCharts.mapIso (S.base.objObjPreimageIso Y) ≪≫
      S.refineCharts.objObjPreimageIso T) ≪≫ (K.first P Q).unitIso.symm.app X⟩

end Stage
end Grid
end SHIGURE.Transition
