import Formal.SHIGURE.Part4.DoubleDescent.InterchangeDouble
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Descent equations on both axes of Definition 10.4

## Implementation notes

P and Q test the unit and triple equations on the horizontal and
vertical families. In the iterated presentation the first test is
imposed on the chart category itself. On the overlap we can use the
whole category of transitions because a map between objects satisfying
the equations carries no additional data.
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

/-- Both one-direction conditions, imposed on the same local family. -/
def both : ObjectProperty K.Double := fun A => P (K.horizontal.obj A) ∧ Q (K.vertical.obj A)

/-- Two-direction descent with all structure maps. -/
abbrev Checked := (K.both P Q).FullSubcategory

/-- After imposing the horizontal condition the vertical identification is
an isomorphism in the category of horizontal transitions on the overlap. -/
abbrev Rows := Data (P.ι ⋙ K.left.apply) (P.ι ⋙ K.right.apply)

/-- The vertical transition underlying an iterated presentation. -/
def read (A : K.Rows P) : Data K.r K.s :=
  ⟨A.obj.obj.obj, (forget K.p' K.q').mapIso A.iso⟩

/-- Impose the remaining condition on the underlying vertical transition. -/
def remaining : ObjectProperty (K.Rows P) := fun A => Q (K.read P A)

/-- A vertical transition after horizontal descent, with both tests. -/
abbrev Iterated := (K.remaining P Q).FullSubcategory

/-- Putting the vertical identification into the horizontal category retains both tests. -/
def pack (A : K.Checked P Q) : K.Iterated P Q :=
  ⟨⟨⟨K.horizontal.obj A.obj, A.property.1⟩, K.lift A.obj⟩, A.property.2⟩

/-- The vertical isomorphism's own arrow equation gives the mixed square. -/
def unpack (B : K.Iterated P Q) : K.Checked P Q :=
  ⟨⟨B.obj.obj.obj.obj, B.obj.obj.obj.iso, (K.read P B.obj).iso, B.obj.iso.hom.comm⟩,
    B.obj.obj.property, B.property⟩

/-- The two constructions recover the given transitions, including both inverses. -/
theorem pack_unpack (B : K.Iterated P Q) : K.pack P Q (K.unpack P Q B) = B := rfl

/-- The underlying transitions are unchanged when passed through the iterated category. -/
theorem unpack_pack (A : K.Checked P Q) : K.unpack P Q (K.pack P Q A) = A := rfl

end Grid
end SHIGURE.Transition
