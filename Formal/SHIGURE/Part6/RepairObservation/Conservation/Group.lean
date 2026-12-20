import Formal.SHIGURE.Part6.RepairObservation.Conservation.Complex
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Defect
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Comparison
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Order

/-! # Order conservation for the scoped abelian groups of Theorem 21.17

## Implementation notes

The integer-linear comparisons use the same additive carriers as (11.4).
Counting requires no bound on the exponent. A common exponent is used
by the dual interpretation, where it specifies the character group.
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

/-- The image of the smaller differential as an actual subgroup of the full image. -/
def smallerImage (R : Selection p q X) : AddSubgroup (L.d1 R Set.univ).range :=
  (allowed L R (Set.subset_univ S)).map (L.d1 R Set.univ).rangeRestrict

/-- Membership tests the original differential at the smaller scope. -/
theorem mem_smallerImage (x : (L.d1 R Set.univ).range) :
    x ∈ smallerImage L S R ↔ x.val ∈ (L.d1 R S).range := by
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨L.inc1 R (Set.subset_univ S) y, ⟨y, rfl⟩, Subtype.ext hy⟩

/-- The final factor as the additive group of residual obstructions. -/
def groupDefect (R : Selection p q X) :
    last (L.inc1 R (Set.subset_univ S)).toIntLinearMap.range
      (L.d1 R Set.univ).toIntLinearMap.ker ≃ₗ[ℤ]
        ((L.d1 R Set.univ).range ⧸ smallerImage L S R) :=
  defectEquiv (L.inc1 R (Set.subset_univ S)).toIntLinearMap.range
    (L.d1 R Set.univ).toIntLinearMap

variable [Finite (L.C1 R Set.univ)]

/-- The original class group is finite whenever the full correction group is finite. -/
theorem finite_H1 : Finite (L.H1 S H) := by
  letI : Finite (L.H1 Set.univ H) :=
    Finite.of_surjective _ (whole L H Set.univ).onto
  exact Finite.of_injective _ (incH1_univ_injective L H S)

/-- Theorem 21.17, multiplication of orders in the frozen group. -/
theorem group_conservation :
    Nat.card (L.C0 R Set.univ ⧸ (L.inc0 R (Set.subset_univ S)).range) *
      (Nat.card (L.H1 Set.univ H) / Nat.card (L.H1 S H)) *
      Nat.card ((L.d1 R Set.univ).range ⧸ smallerImage L S R) = Nat.card (Values L S R) := by
  letI := finite_H1 L S H
  exact product (L.inc1 R (Set.subset_univ S)).toIntLinearMap.range
    (L.d0 R Set.univ).toIntLinearMap.range (L.d1 R Set.univ).toIntLinearMap.ker
    (whole L H Set.univ).le (L.incH1 H (Set.subset_univ S)).toIntLinearMap
    (incH1_univ_injective L H S) (groupParameters L S R).toEquiv
    (groupClass L S H).toEquiv (groupDefect L S R).toEquiv (frozenGroup L S R).toEquiv

/-- Theorem 21.17 for finite abelian groups, including every common exponent.
The third order counts residual classes and makes no assumption on query costs. -/
theorem order [Fintype (Frozen L S)] :
    Nat.card (L.C0 R Set.univ ⧸ (L.inc0 R (Set.subset_univ S)).range) *
      (Nat.card (L.H1 Set.univ H) / Nat.card (L.H1 S H)) *
      Nat.card ((L.d1 R Set.univ).range ⧸ smallerImage L S R) =
        ∏ e : Frozen L S, Nat.card (R.A e.val.val.2.1) :=
  (group_conservation L S H).trans Nat.card_pi

end SHIGURE.Ariadne.Conservation
