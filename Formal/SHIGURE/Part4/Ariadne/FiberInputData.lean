import Formal.SHIGURE.Part4.Ariadne.GapClass
import Mathlib.CategoryTheory.Groupoid

/-! # The repair groupoid of a nonnegative complex in Theorems 11.21 and 11.22

## Implementation notes

Use the actual cochain groups in mathlib. The defining equation makes
sense for any degree-two element, and an object already implies its
closedness. Keep the entire degree-zero label of an arrow, since its
differential alone would discard automorphisms.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

/-- A correction with the prescribed signed differential. -/
structure Object (C : CochainComplex Ab.{u} ℕ) (δ : C.X 2) where
  /-- The correcting cochain. -/
  value : C.X 1
  /-- The sign convention in Theorem 11.21. -/
  law : C.d 1 2 value = -δ

/-- A reidentification of corrections by a degree-zero cochain. -/
structure Move (a b : Object C δ) where
  /-- The full vertex label. -/
  label : C.X 0
  /-- Translation of the corrected cochain. -/
  target : b.value = a.value + C.d 0 1 label

/-- The correction determines the object. -/
@[ext] theorem Object.ext {a b : Object C δ} (h : a.value = b.value) : a = b := by
  cases a
  cases b
  congr

/-- The label determines the reidentification. -/
@[ext] theorem Move.ext {a b : Object C δ} {f g : Move a b} (h : f.label = g.label) : f = g := by
  cases f
  cases g
  congr

/-- The signed equation forces the obstruction to be closed. -/
theorem Object.closed (a : Object C δ) : C.d 2 3 δ = 0 := by
  have h := ConcreteCategory.congr_hom (C.d_comp_d 1 2 3) a.value
  change C.d 2 3 (C.d 1 2 a.value) = 0 at h
  rwa [a.law, map_neg, neg_eq_zero] at h

/-- Composition adds the degree-zero labels in traversal order. -/
instance Object.groupoid : Groupoid (Object C δ) where
  Hom := Move
  id _ := ⟨0, by rw [map_zero, add_zero]⟩
  comp f g := ⟨f.label + g.label, by rw [g.target, f.target, map_add, add_assoc]⟩
  id_comp f := Move.ext (zero_add f.label)
  comp_id f := Move.ext (add_zero f.label)
  assoc f g k := Move.ext (add_assoc f.label g.label k.label)
  inv f := ⟨-f.label, by rw [f.target, map_neg, add_assoc, add_neg_cancel, add_zero]⟩
  inv_comp f := Move.ext (neg_add_cancel f.label)
  comp_inv f := Move.ext (add_neg_cancel f.label)

end SHIGURE.Ariadne.Recovery
