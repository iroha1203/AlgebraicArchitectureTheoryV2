import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Strong lifts and vertical automorphisms in Setting 11.1

## Implementation notes

Keep the base endpoints definitionally those of the given arrow.
This specializes the universe-polymorphic lifting property of mathlib
without identifying arbitrary objects of a fiber. The smaller kernel of
the tower is represented by the vertical group for its first projection.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory
universe u v w t i j
variable {E : Type u} [Category.{v} E] {B : Type w} [Category.{t} B]
  {D : Type i} [Category.{j} D] {X Y Z : E}

/-- Strong opcartesianness over the image of the actual edge. -/
abbrev Strong (F : E ⥤ B) (l : X ⟶ Y) : Prop :=
  F.IsStronglyCocartesian (F.map l) l

/-- Vertical automorphisms are a subgroup of the automorphisms of the object. -/
abbrev Vertical (F : E ⥤ B) (X : E) := (F.mapAut X).ker

/-- The arrow underlying a vertical automorphism. -/
abbrev arrow {F : E ⥤ B} (a : Vertical F X) : X ⟶ X := a.val.hom

/-- Simplify the projected arrow of a vertical automorphism to the identity. -/
@[simp] theorem map_arrow {F : E ⥤ B} (a : Vertical F X) : F.map (arrow a) = 𝟙 _ :=
  congrArg (fun b : Aut (F.obj X) => b.hom) (show F.mapAut X a.val = 1 from a.property)

/-- Multiplication acts in function composition order. -/
theorem arrow_mul {F : E ⥤ B} (a b : Vertical F X) : arrow (a * b) = arrow b ≫ arrow a := rfl

/-- Vertical automorphisms are determined by their arrows. -/
theorem arrow_injective {F : E ⥤ B} : Function.Injective (@arrow _ _ _ _ X F) :=
  fun _ _ h => Subtype.ext (Aut.ext h)

end SHIGURE.Ariadne
