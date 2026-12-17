import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Algebra.Group.Basic

/-! # Shared edge values and vertex labels in Theorem 11.9

## Implementation notes

Use one object per tuple of shared corrections and a group of
labels on shared vertices. Every label is available between any
two objects in this ambient groupoid. Each input functor supplies
only its actual reidentifications. Strict matching tests equality
of both readings without imposing any new law on either input.
-/

noncomputable section
namespace SHIGURE.Ariadne.Expose
open CategoryTheory
universe u v w t i j m n r s u' v' r' s' l o h z

/-- The shared object, with the type of labels held fixed. -/
structure Reading (W : Type u) (G : Type v) where
  /-- The complete tuple of shared edge values. -/
  value : W

variable {W : Type u} {G : Type v} [Group G]

/-- The ambient groupoid records labels in composition order,
as in the groupoid of repairs. -/
instance readingGroupoid : Groupoid (Reading W G) where
  Hom _ _ := G
  id _ := 1
  comp f g := g * f
  id_comp f := mul_one f
  comp_id f := one_mul f
  assoc f g h := (mul_assoc h g f).symm
  inv f := f⁻¹
  inv_comp f := mul_inv_cancel f
  comp_inv f := inv_mul_cancel f

/-- Read the complete label on an arrow. -/
def label {a b : Reading W G} (f : a ⟶ b) : G := f

/-- Transporting a shared endpoint along equality contributes
the identity vertex label. -/
theorem transport {a b : Reading W G} (h : a = b) :
    label (eqToHom h) = 1 := by
  cases h
  rfl

/-- Theorem 11.9. Equality of shared arrows at equal endpoints
is exactly equality of labels. -/
theorem square {a b a' b' : Reading W G} (f : a ⟶ b) (g : a' ⟶ b')
    (ha : a = a') (hb : b = b') :
    f ≫ eqToHom hb = eqToHom ha ≫ g ↔ label f = label g := by
  subst a' b'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end SHIGURE.Ariadne.Expose
