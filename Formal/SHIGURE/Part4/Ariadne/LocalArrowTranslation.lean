import Formal.SHIGURE.Part4.Ariadne.LocalArrowData
import Mathlib.CategoryTheory.Groupoid

/-! # The local solution groupoid in Theorem 11.6

## Implementation notes

The overlap isomorphism in (11.6) specifies a relative vertex cochain.
Keeping only its differential would lose the automorphisms needed to
glue arrows. Translation uses the relative differential to preserve
fixed edges and the complex identity on the piece to preserve faces.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U : Closed K} {H : Frame K R} {a b c : LocalSolution H P U}

/-- Theorem 11.6 API. The relative vertex cochain determines an arrow
between given local solutions. -/
@[ext]
theorem LocalTranslation.ext {f g : LocalTranslation a b} (h : f.value = g.value) :
    f = g := by
  obtain ⟨x, hx⟩ := f
  obtain ⟨y, hy⟩ := g
  change x = y at h
  subst y
  rfl

/-- The local arrows in (11.6) compose by addition of relative vertex cochains. -/
instance LocalSolution.groupoid : Groupoid (LocalSolution H P U) where
  Hom := LocalTranslation
  id _ := ⟨0, by rw [map_zero, add_zero]⟩
  comp f g := ⟨f.value + g.value, by rw [g.target, f.target, map_add, add_assoc]⟩
  id_comp f := LocalTranslation.ext (zero_add f.value)
  comp_id f := LocalTranslation.ext (add_zero f.value)
  assoc f g k := LocalTranslation.ext (add_assoc f.value g.value k.value)
  inv f := ⟨-f.value, by rw [f.target, map_neg, add_assoc, add_neg_cancel, add_zero]⟩
  inv_comp f := LocalTranslation.ext (neg_add_cancel f.value)
  comp_inv f := LocalTranslation.ext (add_neg_cancel f.value)

/-- Local translation API for (11.6). Reduce the identity cochain to zero. -/
@[simp]
theorem LocalTranslation.id_value (a : LocalSolution H P U) :
    LocalTranslation.value (𝟙 a) = 0 := rfl

/-- Local translation API for (11.6). Reduce a composite to the sum in traversal order. -/
@[simp]
theorem LocalTranslation.comp_value (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).value = f.value + g.value := rfl

/-- Local translation API for (11.6). The chosen inverse negates the cochain. -/
theorem LocalTranslation.inv_value (f : a ⟶ b) : (Groupoid.inv f).value = -f.value := rfl

/-- Local translation API for (11.6). Reduce the categorical inverse to negation. -/
@[simp]
theorem LocalTranslation.iso_inv_value (f : a ⟶ b) :
    (CategoryTheory.inv f).value = -f.value := by
  rw [← Groupoid.inv_eq_inv, LocalTranslation.inv_value]

/-- Local translation API for (11.6). Transport along equality contributes zero. -/
theorem LocalTranslation.eqToHom_value (e : a = b) :
    LocalTranslation.value (eqToHom e) = 0 := by
  cases e
  rfl

/-- Theorem 11.6. Move a local solution by any relative vertex cochain,
including the extension of an overlap isomorphism. -/
def LocalSolution.translate (a : LocalSolution H P U) (v : LocalKernel.C0 P U R) :
    LocalSolution H P U where
  h := a.h + LocalKernel.d0 P U R v
  equation := by
    change U.d1 R (a.h.val + U.d0 R v.val) = -U.delta H
    rw [map_add, U.d1_d0 H, add_zero, a.equation]

/-- Translation API for (11.6). Reduce the new edge correction to the prescribed sum. -/
@[simp]
theorem LocalSolution.translate_h (a : LocalSolution H P U) (v : LocalKernel.C0 P U R) :
    (a.translate v).h = a.h + LocalKernel.d0 P U R v := rfl

/-- Theorem 11.6. Retain the chosen cochain in the arrow to the translated solution. -/
def LocalSolution.move (a : LocalSolution H P U) (v : LocalKernel.C0 P U R) :
    a ⟶ a.translate v :=
  ⟨v, rfl⟩

/-- Translation API for (11.6). Reduce the constructed arrow's value to its input. -/
@[simp]
theorem LocalSolution.move_value (a : LocalSolution H P U) (v : LocalKernel.C0 P U R) :
    (a.move v).value = v := rfl

end SHIGURE.Ariadne
