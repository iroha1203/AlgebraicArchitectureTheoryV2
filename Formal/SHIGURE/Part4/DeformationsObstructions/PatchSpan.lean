import Formal.SHIGURE.Part4.DeformationsObstructions.PatchColumns

/-! # All coordinate choices generate the Fitting ideal in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra Extension
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V : Type v} {n : ℕ} (F : Fin n → MvPolynomial V B)

open Fitting
variable [Fintype V]

/-- The cardinality of the complement is precisely the relative dimension. -/
theorem size (s : ℕ) (h : Fintype.card V = n + s) (c : Fin n ↪ V) :
    Nat.card (Rest c) = s := by
  classical
  have e := Fintype.card_congr (split c)
  rw [Fintype.card_sum,Fintype.card_fin,h] at e
  rw [Nat.card_eq_fintype_card]
  exact Nat.add_left_cancel e

/-- Equality of ideals, including the case of zero equations. -/
theorem span (s : ℕ) (h : Fintype.card V = n + s) :
    ideal F s = Ideal.span (Set.range fun c : Fin n ↪ V => delta F (split c)) := by
  rw [fitting F s h]
  apply le_antisymm
  · rw [minors_embeddings]
    apply Ideal.span_le.mpr
    rintro _ ⟨r,c,rfl⟩
    obtain ⟨d,hd⟩ := reorder F r c
    exact Ideal.subset_span ⟨d,(delta_split F d).trans hd.symm⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨c,rfl⟩
    exact minor_mem (full F (coords F)) _root_.id c

end SHIGURE.SmoothPatch
