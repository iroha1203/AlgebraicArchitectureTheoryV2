import Formal.SHIGURE.Part4.Ariadne.FiberMove
import Mathlib.CategoryTheory.Groupoid

/-! # The local action groupoid in Theorem 11.7, equation (11.10)

## Implementation notes

The section indexes the object type because the action on the same
pair of coordinates depends on that section. An instance on `Point S`
alone would leave this choice undetermined. Each arrow retains its
vertex label in `B`, since passing to the image of the displacement
would identify distinct automorphisms.
-/

noncomputable section
namespace SHIGURE.Ariadne.Fiber
open Blocks CategoryTheory
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]

/-- A point of (11.9) in the coordinates determined by the chosen section. -/
@[ext]
structure Object (S : System k X Z V B) (s : Blocks.Section S.D) where
  /-- The public value and the internal kernel coordinate. -/
  point : Point S

variable {S : System k X Z V B} {s : Blocks.Section S.D}

/-- Theorem 11.7. All vertex reidentifications in (11.10) compose by addition. -/
instance Object.groupoid : Groupoid.{t} (Object S s) where
  Hom p q := {b : B // q.point = move S s p.point b}
  id p := ⟨0, (move_zero S s p.point).symm⟩
  comp f g := ⟨f.val + g.val, by
    obtain ⟨b, hb⟩ := f
    obtain ⟨c, hc⟩ := g
    dsimp only
    rw [hc, hb, move_add]⟩
  id_comp f := Subtype.ext (zero_add f.val)
  comp_id f := Subtype.ext (add_zero f.val)
  assoc f g h := Subtype.ext (add_assoc f.val g.val h.val)
  inv f := ⟨-f.val, by
    obtain ⟨b, hb⟩ := f
    dsimp only
    rw [hb, move_add, add_neg_cancel, move_zero]⟩
  inv_comp f := Subtype.ext (neg_add_cancel f.val)
  comp_inv f := Subtype.ext (add_neg_cancel f.val)

variable {p q r : Object S s}

/-- Read the original vertex correction of (11.10) for comparison on overlaps. -/
def label (f : p ⟶ q) : B := f.val

/-- The action in (11.10) recovers the target from the source and the vertex label. -/
theorem target (f : p ⟶ q) : q.point = move S s p.point (label f) := f.property

/-- For fixed endpoints in (11.10), the vertex label determines the whole arrow. -/
@[ext]
theorem hom_ext {f g : p ⟶ q} (h : label f = label g) : f = g := Subtype.ext h

/-- Label API for (11.10). Reduce the identity label to zero. -/
@[simp]
theorem label_id (p : Object S s) : label (𝟙 p) = 0 := rfl

/-- Label API for (11.10). Reduce a composite to the sum in traversal order. -/
@[simp]
theorem label_comp (f : p ⟶ q) (g : q ⟶ r) : label (f ≫ g) = label f + label g := rfl

/-- The chosen inverse in the action groupoid of (11.10) negates the label. -/
theorem label_inv (f : p ⟶ q) : label (Groupoid.inv f) = -label f := rfl

/-- Label API for (11.10). Reduce a categorical inverse to negation. -/
@[simp]
theorem label_category_inv (f : p ⟶ q) : label (CategoryTheory.inv f) = -label f := by
  rw [← Groupoid.inv_eq_inv, label_inv]

/-- In the comparisons of (11.8), transport along equality contributes zero. -/
theorem label_eqToHom (e : p = q) : label (eqToHom e) = 0 := by
  cases e
  rfl

end SHIGURE.Ariadne.Fiber
