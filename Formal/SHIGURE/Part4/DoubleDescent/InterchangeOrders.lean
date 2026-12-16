import Formal.SHIGURE.Part4.DoubleDescent.InterchangeTranspose
import Formal.SHIGURE.Part4.DoubleDescent.InterchangePack

/-! # Both orders of the descent equations in Theorem 10.6

## Implementation notes

The involution interchanges the two proofs as well as the transitions.
The two orders therefore agree on the underlying local family directly,
before choosing any quasi-inverse to a single descent comparison.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]

namespace Grid
variable (K : Grid C D E H)
  (P : ObjectProperty (Data K.p K.q)) (Q : ObjectProperty (Data K.r K.s))

/-- Exchange the two tests together with the transitions. -/
def switchAxes : K.Checked P Q ⥤ K.transpose.Checked Q P where
  obj A := ⟨K.swap.obj A.obj, A.property.2, A.property.1⟩
  map f := ObjectProperty.homMk (K.swap.map f.hom)

/-- Symmetry of the category satisfying the two descent equations. -/
def switchEquivalence : K.Checked P Q ≌ K.transpose.Checked Q P where
  functor := K.switchAxes P Q
  inverse := K.transpose.switchAxes Q P
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Use the vertical category as chart category, then impose the horizontal equations. -/
def second : K.Checked P Q ≌ K.transpose.Iterated Q P :=
  (K.switchEquivalence P Q).trans (K.transpose.first Q P)

/-- The same two-direction data presented in the two orders. -/
def exchange : K.Iterated P Q ≌ K.transpose.Iterated Q P :=
  (K.first P Q).symm.trans (K.second P Q)

/-- The comparison keeps the chart object fixed. -/
theorem exchange_obj (A : K.Iterated P Q) :
    ((K.exchange P Q).functor.obj A).obj.obj.obj.obj = A.obj.obj.obj.obj := rfl

/-- Its action on every local family of structure maps is the identity. -/
theorem exchange_map {A B : K.Iterated P Q} (f : A ⟶ B) :
    ((K.exchange P Q).functor.map f).hom.app.hom.app = f.hom.app.hom.app := rfl

end Grid
end SHIGURE.Transition
