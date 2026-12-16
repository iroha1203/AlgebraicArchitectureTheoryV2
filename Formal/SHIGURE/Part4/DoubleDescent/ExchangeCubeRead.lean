import Formal.SHIGURE.Part4.DoubleDescent.InterchangeConditions

/-! # Reading a remaining direction in Theorem 10.6

## Implementation notes

After horizontal descent, the vertical overlap is a category of
horizontal transitions. Whiskering both comparisons with its forgetful
functor retains the exchange maps fixed in Theorem 10.6. Choosing new
comparisons on the underlying objects could change the vertical
identification. The projection takes composites to composites by
definition, including the composites in the inverse identification.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type a} [Category.{b} E] {H : Type c} [Category.{d} H]
  {A : Type u'} [Category.{v'} A] {B : Type w'} [Category.{t'} B]

namespace Grid
variable (K : Grid C D E H) {P : ObjectProperty (Data K.p K.q)}
  {F : A ⥤ P.FullSubcategory} {G : B ⥤ Data K.p' K.q'} {p q : A ⥤ B}
  (L : Change p q (P.ι ⋙ K.left.apply) (P.ι ⋙ K.right.apply) F G)

/-- The underlying vertical change in Theorem 10.6 uses the two
comparisons supplied by the change on horizontal descent data. -/
def underlyingChange : Change p q K.r K.s
    (F ⋙ P.ι ⋙ forget K.p K.q) (G ⋙ forget K.p' K.q') where
  src := Functor.isoWhiskerRight L.src (forget K.p' K.q')
  tgt := Functor.isoWhiskerRight L.tgt (forget K.p' K.q')

/-- In the induction of Theorem 10.6, `Grid.read` recovers the transported
vertical transition for any input transition, before the cocycle test. -/
theorem read_move (X : Data p q) :
    K.read P (L.move X) = (K.underlyingChange L).move X := rfl

end Grid
end SHIGURE.Transition
