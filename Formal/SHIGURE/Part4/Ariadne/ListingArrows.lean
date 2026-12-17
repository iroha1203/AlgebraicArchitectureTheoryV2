import Formal.SHIGURE.Part4.Ariadne.ListingLabels

/-! # All local reidentifications in Theorem 11.7, step 5

Compare the two finite sets on arbitrary pairs first. On objects of
the local action groupoid, each surviving label determines an arrow
with the specified endpoints by `Fiber.hom_ext`.
-/

namespace SHIGURE.Ariadne.Listing
open Blocks Effective
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B)
variable (T : Y →ₗ[k] X) [Fintype B] [DecidableEq k]
  (xs : List (X →ₗ[k] k)) (zs : List (Z →ₗ[k] k))
  (sx : ∀ x x' : X, (∀ a ∈ xs, a x = a x') → x = x')
  (sz : ∀ z z' : Z, (∀ a ∈ zs, a z = a z') → z = z')

include sx sz in
/-- Theorem 11.7, step 5. The two enumerations agree on every label
after recovery by (11.9), for any linear lift. The finite field and
bases supply the vertex enumeration and separating coordinate tests. -/
theorem labels_eq (p q : Z × X) :
    labels A T xs zs p q = original A xs zs (decode A T p) (decode A T q) := by
  unfold labels original
  exact Finset.filter_congr fun b _ => Effective.reident_decode A T xs zs sx sz p q b

include sx sz in
/-- Theorem 11.7, step 5. Membership API for `original`. The two
support bases separate vectors, so the finite field tests detect
exactly the original displacement by the vertex differential. -/
theorem mem_original_iff (p q : X × Z) (b : B) :
    b ∈ original A xs zs p q ↔ q = Effective.translate A p b := by
  simp only [original, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Effective.arrow_iff A xs zs sx sz p q b

open CategoryTheory
variable (cols : List X) (rows : List (Y →ₗ[k] k))
  (span : Submodule.span k {x | x ∈ cols} = ⊤)
  (sep : ∀ y y' : Y, (∀ a ∈ rows, a y = a y') → y = y')

include sx sz in
/-- Theorem 11.7, step 5. Membership API for `labels` on the objects
of (11.9). The given bases supply spanning columns and separating rows
for elimination and comparison. Enumerating the finite vertex space
retains each arrow of (11.10), including those fixing the source. -/
theorem mem_labels_iff (p q : Fiber.Object A (Eliminate.sectionMap A.D cols rows span sep))
    (b : B) :
    b ∈ labels A (prepare A cols rows) xs zs (pair A p.point) (pair A q.point) ↔
      ∃ f : p ⟶ q, Fiber.label f = b := by
  simp only [labels, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Effective.hom_iff A cols rows span sep xs zs sx sz p q b

end SHIGURE.Ariadne.Listing
