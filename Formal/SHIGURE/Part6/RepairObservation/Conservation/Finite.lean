import Formal.SHIGURE.Part6.RepairObservation.Conservation.Field
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Group
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

/-! # Orders and dimensions for the examples over the three-element field

## Implementation notes

We count the native groups first. Recovering the dimensions uses the
same additive carriers and the injective scope map. This allows the
tables of repaired operations from Chapter 11 to determine actual
cohomology dimensions, including when there are nontrivial stabilizers.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
open Module
variable (H : Frame K R)

/-- Three successive factors followed by the frozen total. -/
abbrev Figures := ℕ × ℕ × ℕ × ℕ

/-- The four actual orders in the product formula. -/
def orders : Figures :=
  (Nat.card (L.C0 R Set.univ ⧸ (L.inc0 R (Set.subset_univ S)).range),
   Nat.card (L.H1 Set.univ H) / Nat.card (L.H1 S H),
   Nat.card ((L.d1 R Set.univ).range ⧸ smallerImage L S R),
   Nat.card (Values L S R))

/-- Every row of orders satisfies the product formula. -/
theorem multiply [Finite (L.C1 R Set.univ)] :
    (orders L S H).1 * (orders L S H).2.1 * (orders L S H).2.2.1 = (orders L S H).2.2.2 :=
  group_conservation L S H

/-- Convert a measured dimension into the order of the corresponding group. -/
def powers (r : Figures) : Figures :=
  (3 ^ r.1, 3 ^ r.2.1, 3 ^ r.2.2.1, 3 ^ r.2.2.2)

/-- Recover the dimension of a space from its finite order. -/
theorem dimension_of_order {M : Type*} [AddCommGroup M] [Module (ZMod 3) M]
    {n : ℕ} (h : Nat.card M = 3 ^ n) : finrank (ZMod 3) M = n := by
  letI : Finite M := Nat.finite_of_card_ne_zero (h.symm ▸ (pow_ne_zero n (by decide : 3 ≠ 0)))
  apply Nat.pow_right_injective (by decide : 2 ≤ 3)
  change 3 ^ finrank (ZMod 3) M = (3 : ℕ) ^ n
  rw [← h, Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]

variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The four actual contributions in the dimension law. -/
def dimensions : Figures :=
  (finrank k (Parameters L S k lin),
   finrank k (classes L H k lin Set.univ) - finrank k (classes L H k lin S),
   finrank k (Obstruction L S k lin), finrank k (Values L S R))

/-- The additive carriers agree in both realizations of the middle factor. -/
theorem class_order [Finite (L.C1 R Set.univ)] :
    Nat.card (classes L H k lin Set.univ ⧸ (includeClasses L (Set.subset_univ S) H k lin).range) =
      Nat.card (L.H1 Set.univ H) / Nat.card (L.H1 S H) := by
  letI : Finite (classes L H k lin S) := finite_H1 L S H
  exact quotient_order _ (includeClasses_injective L (Set.subset_univ S) H k lin)

section Three
variable [∀ x, Module (ZMod 3) (R.A x)]
  (l : ∀ (e : Edge V) (r : ZMod 3) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- Read an entire row of dimensions from the group orders, preserving all three factors. -/
theorem dimensions_of_orders [Finite (L.C1 R Set.univ)] {a : Figures}
    (h : orders L S H = powers a) : dimensions L S H (ZMod 3) l = a := by
  letI : Finite (classes L H (ZMod 3) l Set.univ) := finite_H1 L Set.univ H
  have p := congrArg Prod.fst h
  have c := congrArg (fun r => r.2.1) h
  have t := congrArg (fun r => r.2.2.1) h
  have f := congrArg (fun r => r.2.2.2) h
  unfold dimensions
  rw [← quotient_dimension (includeClasses L (Set.subset_univ S) H (ZMod 3) l)
    (includeClasses_injective L (Set.subset_univ S) H (ZMod 3) l)]
  exact Prod.ext (dimension_of_order (M := Parameters L S (ZMod 3) l) p)
    (Prod.ext (dimension_of_order ((class_order L S H (ZMod 3) l).trans c))
      (Prod.ext (dimension_of_order (M := Obstruction L S (ZMod 3) l) t)
        (dimension_of_order (M := Values L S R) f)))

end Three
end SHIGURE.Ariadne.Conservation
