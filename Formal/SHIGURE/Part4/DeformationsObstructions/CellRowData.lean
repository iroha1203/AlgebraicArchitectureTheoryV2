import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSupport
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffData

/-! # Product coordinates on the groups in a single horizontal row

## Implementation notes

The coordinate group may depend on the cell, but is unchanged when that cell
survives restriction. It suffices to identify the projections of global values.
We derive the corresponding identity for all local sections by extension by zero.
-/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Cone
universe u v w t z r
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {M : Coeff.{u,v,w} U} {Y : Ab.{r}} {cut : ∀ A, Y →+ sections M A} {n : ℕ}

/-- A presentation by cells in one degree. No exactness is assumed. -/
structure Coordinates (M : Coeff.{u,v,w} U) (Y : Ab.{r})
    (cut : ∀ A, Y →+ sections M A) where
  /-- Cells where the value is free. -/
  J : Type t
  /-- Coefficient of each cell. -/
  G : J → Ab.{z}
  /-- Indices of the pieces containing each cell. -/
  support : J → Set I
  /-- The pieces cover the cells. -/
  covered : ∀ j, (support j).Nonempty
  /-- The global product description. -/
  ambient : Y ≃+ (∀ j, G j)
  /-- The product on an intersection uses just the surviving cells. -/
  piece : ∀ {n} (s : Simplex I n), sections M (overlap U s) ≃+
    (∀ j : {j // Supported (support j) s}, G j.val)
  /-- Restricting a global element retains its surviving entries. -/
  project : ∀ {n} (s : Simplex I n) (x : Y) j, piece s (cut _ x) j = ambient x j.val
  /-- Composition of restrictions from the ambient object. -/
  natural : ∀ {A B : Region U} (h : A ≤ B) (x : Y), res M h (cut B x) = cut A x

end SHIGURE.Cech
