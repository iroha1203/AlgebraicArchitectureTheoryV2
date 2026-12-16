import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsDetection
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsTransport
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeRead
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionStage

/-! # A descent step with the remaining unit and triple equations

## Implementation notes

Apply detection to the change on the underlying arrows. The
transition on overlaps still carries its horizontal compatibility.
This separates the proof of the remaining tests from the construction
of the comparison on the original categories.
-/

noncomputable section
namespace SHIGURE.Transition.Grid
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d' j k l m
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type a} [Category.{b} E] {H : Type c} [Category.{d} H]
  {A : Type u'} [Category.{v'} A] {B : Type w'} [Category.{t'} B]
  {U : Type a'} [Category.{b'} U] {T : Type c'} [Category.{d'} T]
  {U' : Type j} [Category.{k} U'] {T' : Type l} [Category.{m} T']
  (K : Grid C D E H) {P : ObjectProperty (Data K.p K.q)}
  {F : A ⥤ P.FullSubcategory} {G : B ⥤ Data K.p' K.q'} {p q : A ⥤ B}
  (L : Change p q (P.ι ⋙ K.left.apply) (P.ι ⋙ K.right.apply) F G)
  (V : Tests p q U T) (W : Tests K.r K.s U' T')
  {J : U ⥤ U'} {R : T ⥤ T'} [J.Faithful] [R.Faithful]
  (Z : Tests.Exchange (K.underlyingChange L) V W J R)

/-- Detect the tests of the remaining direction on the actual overlap maps. -/
theorem detect_remaining (Z : Tests.Exchange (K.underlyingChange L) V W J R)
    (X : Data p q) : V.valid X ↔ K.remaining P W.valid (L.move X) :=
  Z.detect X

/-- One descent step recovers all objects and arrows satisfying the
remaining equations of Definition 10.2. -/
theorem step_equiv [F.IsEquivalence] [G.Full] [G.Faithful] :
    (TensorLaws.restrict L.apply V.valid (K.remaining P W.valid)
      (K.detect_remaining L V W Z)).IsEquivalence :=
  L.checked _ _ (K.detect_remaining L V W Z)
    (fun e => W.transport ((K.readFunctor P).mapIso e))

end SHIGURE.Transition.Grid
