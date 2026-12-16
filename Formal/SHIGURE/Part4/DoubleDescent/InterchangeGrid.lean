import Formal.SHIGURE.Part4.DoubleDescent.TransitionChange

/-! # The four restriction comparisons of Definition 10.4

## Implementation notes

Use C for the local families, D and E for the two kinds of double
overlaps, and H for their common refinement. There are four exchange
isomorphisms. Recording them as two changes of chart category lets
the same functors act on transitions and on arbitrary maps.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]

/-- Restrictions to the two kinds of overlap and all four comparison isomorphisms. -/
structure Grid (C : Type u) [Category.{v} C] (D : Type w) [Category.{t} D]
    (E : Type u') [Category.{v'} E] (H : Type w') [Category.{t'} H] where
  /-- First horizontal projection. -/
  p : C ⥤ D
  /-- Second horizontal projection. -/
  q : C ⥤ D
  /-- First vertical projection. -/
  r : C ⥤ E
  /-- Second vertical projection. -/
  s : C ⥤ E
  /-- First horizontal projection on vertical overlaps. -/
  p' : E ⥤ H
  /-- Second horizontal projection on vertical overlaps. -/
  q' : E ⥤ H
  /-- First vertical projection on horizontal overlaps. -/
  r' : D ⥤ H
  /-- Second vertical projection on horizontal overlaps. -/
  s' : D ⥤ H
  /-- Comparisons at the first vertical projection. -/
  left : Change p q p' q' r r'
  /-- Comparisons at the second vertical projection. -/
  right : Change p q p' q' s s'

namespace Grid
variable (K : Grid C D E H)

/-- Interchanging directions reverses all four comparisons. -/
def transpose : Grid C E D H :=
  ⟨K.r, K.s, K.p, K.q, K.r', K.s', K.p', K.q',
    ⟨K.left.src.symm, K.right.src.symm⟩,
    ⟨K.left.tgt.symm, K.right.tgt.symm⟩⟩

/-- Transposing twice restores the same projections and comparisons. -/
theorem transpose_transpose : K.transpose.transpose = K := rfl

/-- Equation (10.1) in H, written as the condition on the vertical arrow. -/
def Mixed {X : C} (θ : K.p.obj X ≅ K.q.obj X) (η : K.r.obj X ≅ K.s.obj X) : Prop :=
  K.p'.map η.hom ≫ (K.right.move ⟨X, θ⟩).iso.hom =
    (K.left.move ⟨X, θ⟩).iso.hom ≫ K.q'.map η.hom

/-- The four comparison arrows in the mixed square, with their orientations. -/
theorem mixed_iff {X : C} (θ : K.p.obj X ≅ K.q.obj X) (η : K.r.obj X ≅ K.s.obj X) :
    K.Mixed θ η ↔
      K.p'.map η.hom ≫ K.right.src.hom.app X ≫ K.s'.map θ.hom ≫ K.right.tgt.inv.app X =
        (K.left.src.hom.app X ≫ K.r'.map θ.hom ≫ K.left.tgt.inv.app X) ≫ K.q'.map η.hom :=
  Iff.rfl

end Grid
end SHIGURE.Transition
