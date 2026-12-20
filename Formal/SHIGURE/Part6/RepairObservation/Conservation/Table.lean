import Formal.SHIGURE.Part6.RepairObservation.Conservation.Finite
import Formal.SHIGURE.Part4.Ariadne.ClassifyAction

/-! # Reading the four scopes of a two-candidate example

## Implementation notes

The class counts of Chapter 11 concern actual repaired operations.
A nonzero entry supplies a base repair for Theorem 11.5. The resulting
cardinality of degree-one cohomology is independent of that base repair.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
variable (H : Frame K R)

/-- The four scopes in the order used by the original tables. -/
def four {I A : Type*} (a b : I) (f : Set I → A) :=
  (f ∅, f {a}, f {b}, f Set.univ)

/-- A nonempty component count computes native degree-one cohomology. -/
theorem from_components {n : ℕ} (hn : n ≠ 0)
    (h : Nat.card (Components H L S) = n) : Nat.card (L.H1 S H) = n := by
  obtain ⟨c⟩ := (Nat.card_ne_zero.mp (h.symm ▸ hn)).1
  obtain ⟨a, _⟩ := Quotient.exists_rep c
  exact (Nat.card_congr (Repair.based a)).trans h

/-- Read the original class table as four orders of the actual H¹ groups. -/
theorem four_classes (a b : L.Candidate) {n₀ n₁ n₂ n₃ : ℕ}
    (h : four a b (fun T => Nat.card (Components H L T)) = (n₀, n₁, n₂, n₃))
    (pos : n₀ ≠ 0 ∧ n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₃ ≠ 0) :
    four a b (fun T => Nat.card (L.H1 T H)) = (n₀, n₁, n₂, n₃) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := pos
  exact Prod.ext (from_components L ∅ H h₀ (congrArg Prod.fst h))
    (Prod.ext (from_components L {a} H h₁ (congrArg (fun r => r.2.1) h))
    (Prod.ext (from_components L {b} H h₂ (congrArg (fun r => r.2.2.1) h))
      (from_components L Set.univ H h₃ (congrArg (fun r => r.2.2.2) h))))

variable [Finite (L.C1 R Set.univ)]

/-- Quotienting a trivial source leaves a single class. -/
theorem singleton_quotient {A : Type*} [AddCommGroup A] [Subsingleton A]
    (N : AddSubgroup A) : Nat.card (A ⧸ N) = 1 := by
  letI : Subsingleton (A ⧸ N) := (QuotientAddGroup.mk'_surjective N).subsingleton
  exact Nat.card_unique

/-- If every vertex is fixed, only the class and obstruction orders can vary. -/
theorem fixed_row [Subsingleton (L.C0 R Set.univ)] {u t : ℕ}
    (classes : Nat.card (L.H1 Set.univ H) / Nat.card (L.H1 S H) = u) (pos : 0 < u)
    (total : Nat.card (Values L S R) = u * t) :
    orders L S H = (1, u, t, u * t) := by
  have par : Nat.card (L.C0 R Set.univ ⧸ (L.inc0 R (Set.subset_univ S)).range) = 1 :=
    singleton_quotient _
  have law := group_conservation L S H
  rw [par, classes, one_mul, total] at law
  exact Prod.ext par (Prod.ext classes (Prod.ext (Nat.eq_of_mul_eq_mul_left pos law) total))

/-- Without any faces the residual defect group is trivial. -/
theorem no_faces_row [IsEmpty K.F] {u t : ℕ}
    (classes : Nat.card (L.H1 Set.univ H) / Nat.card (L.H1 S H) = u) (pos : 0 < u)
    (total : Nat.card (Values L S R) = t * u) :
    orders L S H = (t, u, 1, t * u) := by
  letI : Subsingleton (L.d1 R Set.univ).range :=
    ⟨fun x y => Subtype.ext (Subtype.ext (funext fun i => isEmptyElim i))⟩
  have test : Nat.card ((L.d1 R Set.univ).range ⧸ smallerImage L S R) = 1 :=
    singleton_quotient _
  have law := group_conservation L S H
  rw [test, classes, mul_one, total] at law
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right pos law) (Prod.ext classes (Prod.ext test total))

variable [∀ x, Module (ZMod 3) (R.A x)]
  (l : ∀ (e : Edge V) (r : ZMod 3) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- Transform all four rows of the order table to the corresponding dimensions. -/
theorem four_dimensions (a b : L.Candidate) {r₀ r₁ r₂ r₃ : Figures}
    (h : four a b (fun T => orders L T H) = (powers r₀, powers r₁, powers r₂, powers r₃)) :
    four a b (fun T => dimensions L T H (ZMod 3) l) = (r₀, r₁, r₂, r₃) :=
  Prod.ext (dimensions_of_orders L ∅ H l (congrArg Prod.fst h))
    (Prod.ext (dimensions_of_orders L {a} H l (congrArg (fun r => r.2.1) h))
    (Prod.ext (dimensions_of_orders L {b} H l (congrArg (fun r => r.2.2.1) h))
      (dimensions_of_orders L Set.univ H l (congrArg (fun r => r.2.2.2) h))))

end SHIGURE.Ariadne.Conservation
