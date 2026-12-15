import Formal.SHIGURE.Part4.DeformationsObstructions.SupportCriterion
import Formal.SHIGURE.Part2.Quantities.Representation

/-! # Original Laws on free parameter charts (Theorem 12.11) -/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

open Quantities
variable {sig : Signature.{u}} {A : Structure sig} (P : Presentation k A)
  {m : ℕ} (q : P.Candidate (MvPolynomial (Fin m) k))

/-- Restrict the given quantities to a partial chart, retaining the
original parameters as labels. -/
def restrictCandidate (S : Finset (Fin m)) : P.Candidate (MvPolynomial (Fin m) k) :=
  fun j x => retain k S (q j x)

/-- The residual ideal of the given free chart by specialization of (5.2). -/
def chartIdeal : Ideal (MvPolynomial (Fin m) k) :=
  P.residualIdeal.map (P.evaluate q).toRingHom

/-- Theorem 12.11 on the actual two sides of every required Law of
Chapter 5, without a presentation change of the ambient algebra. -/
theorem all_laws_iff (r : ℕ) :
    (∀ S : Finset (Fin m), S.card ≤ r → P.Holds (restrictCandidate P q S)) ↔
      chartIdeal P q ≤ squarefreeIdeal k (Fin m) r := by
  rw [← partial_change_iff]
  refine forall_congr' fun S => forall_congr' fun _ => ?_
  rw [P.holds_iff_residualIdeal_le_ker]
  unfold restrictCandidate
  rw [← P.evaluate_natural]
  change _ ↔ P.residualIdeal.map (P.evaluate q).toRingHom ≤ RingHom.ker (retain k S)
  rw [Ideal.map_le_iff_le_comap]
  rfl

/-- Equivalently, test the inclusion on the original residual generators. -/
theorem chartIdeal_le_iff (J : Ideal (MvPolynomial (Fin m) k)) :
    chartIdeal P q ≤ J ↔ ∀ l e, P.evaluate q (P.residual l e) ∈ J := by
  rw [chartIdeal, Ideal.map_le_iff_le_comap, P.residualIdeal_le_iff]
  rfl

end SHIGURE.PartialChange
