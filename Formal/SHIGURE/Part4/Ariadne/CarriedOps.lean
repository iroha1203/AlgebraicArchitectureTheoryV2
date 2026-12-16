import Formal.SHIGURE.Part4.Ariadne.CarriedData

/-! # Edge operations under a recorded change of origin in Proposition 11.5a

The original regular action determines the conjugated function at every
input. Reading this function at zero gives the transported edge condition,
including when the recorded change moves a fixed vertex.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate} {H : Frame K R}

namespace ActionRule.Carried
open ActionData
attribute [local instance] ActionRule.output
variable (A : Recorded H L S)

/-- Equivariance of the original edge gives the affine formula of Proposition 11.5a
after subtracting the change at the source and adding the change at the target. -/
theorem displayed_eq_affine :
    displayed A = affine R (read R (original A) + R.d0 (shift A)) := by
  funext e b
  change original A e (b - shift A e.1) + shift A e.2.1 =
    R.edgeRho e b + (original A e 0 + R.d0 (shift A) e)
  rw [(regular_equivariant_iff R _).mp (allowed A).equivariant e (b - shift A e.1),
    map_sub, R.d0_edge, sub_add_eq_add_sub, sub_add_eq_add_sub, add_assoc,
    add_sub_assoc, add_sub_assoc]

/-- Evaluation at zero gives the forward coordinate change of Proposition 11.5a. -/
theorem read_displayed :
    read R (displayed A) = read R (original A) + R.d0 (shift A) := by
  rw [displayed_eq_affine, read_affine]

/-- The same record recovers the original coordinates on every edge. -/
theorem read_original :
    read R (original A) = read R (displayed A) - R.d0 (shift A) := by
  rw [read_displayed, add_sub_cancel_right]

/-- Undoing the change recovers the entire original operation in Proposition 11.5a. -/
theorem original_eq_affine :
    original A = affine R (read R (displayed A) - R.d0 (shift A)) := by
  rw [← read_original, affine_read R _ (allowed A).equivariant]

/-- The transported test of Proposition 11.5a recovers exactly the original
zero condition, independently of which edges are forbidden. -/
theorem forbidden_iff (e : Edge V) :
    read R (displayed A) e = R.d0 (shift A) e ↔ read R (original A) e = 0 := by
  rw [read_displayed]
  change read R (original A) e + R.d0 (shift A) e = R.d0 (shift A) e ↔ _
  exact add_eq_right

/-- On each forbidden edge the primitive pinning test supplies the transported value. -/
theorem forbidden (e : L.Candidate) (he : e ∉ S) :
    read R (displayed A) e.val = R.d0 (shift A) e.val :=
  (forbidden_iff A e.val).mpr (((allowed A).pinned.2 e he 0).trans (map_zero _))

/-- Conjugation preserves the primitive equivariance Law at every input. -/
theorem displayed_equivariant : (regular (R := R) (displayed A)).Equivariant := by
  rw [displayed_eq_affine]
  exact affine_equivariant R _

/-- Lemma 11.3 preserves the signed face equation, hence every primitive face Law
of the displayed model in Proposition 11.5a. -/
theorem displayed_laws : (regular (R := R) (displayed A)).Laws H := by
  rw [displayed_eq_affine, affine_laws_iff, map_add, H.d1_d0, add_zero]
  exact (laws_iff H _ (allowed A).equivariant).mp (allowed A).laws

end ActionRule.Carried
end SHIGURE.Ariadne
