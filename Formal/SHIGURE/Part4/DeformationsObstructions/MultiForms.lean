import Formal.SHIGURE.Part4.DeformationsObstructions.MultiStep

/-! # Symmetry and separate linearity for Setting 12.15 -/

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
