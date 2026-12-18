import Formal.SHIGURE.Part4.DeformationsObstructions.MultiStep

/-! # Symmetry and separate linearity for Setting 12.15

## Implementation notes

Form writes the scalar law as a product in k so that polynomial
induction can use ring identities directly. IsLinearMap uses the
scalar action instead. Form.iff_isLinearMap identifies these two laws
and allows use of the standard bundled construction IsLinearMap.mk'.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)
namespace Terms
variable (F G : Terms ι k)

/-- Additivity and homogeneity in one argument. -/
structure Form (f : (ι → k) → k) : Prop where
  /-- Additivity in the indicated slot. -/
  add : ∀ x y, f (x + y) = f x + f y
  /-- Scaling one direction scales its coefficient. -/
  scale : ∀ (r : k) x, f (r • x) = r * f x

/-- Multiplication in the codomain is its regular scalar action. -/
theorem Form.iff_isLinearMap {f : (ι → k) → k} : Form f ↔ IsLinearMap k f :=
  ⟨fun h => ⟨h.add, h.scale⟩, fun h => ⟨h.map_add, h.map_smul⟩⟩

/-- Two adjacent transpositions suffice. Linearity in the other
arguments will follow from these identities. -/
structure Symmetric : Prop where
  /-- Symmetry of the second coefficient. -/
  swap : ∀ u v, F.b u v = F.b v u
  /-- Interchanging the first two directions. -/
  left : ∀ u v w, F.c u v w = F.c v u w
  /-- Interchanging the last two directions. -/
  right : ∀ u v w, F.c u v w = F.c u w v
  /-- The first coefficient is linear. -/
  first : Form F.d
  /-- The second coefficient is linear in its first direction. -/
  second : ∀ v, Form (fun u => F.b u v)
  /-- The third coefficient is linear in its first direction. -/
  third : ∀ v w, Form (fun u => F.c u v w)

end Terms

end SHIGURE.Mixed
