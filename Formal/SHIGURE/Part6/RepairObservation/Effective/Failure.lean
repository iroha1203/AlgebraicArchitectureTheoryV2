import Formal.SHIGURE.Part6.RepairObservation.Effective.Field
import Formal.SHIGURE.Part6.RepairObservation.Effective.Decision

/-! # Dual certificates at the original input

Proposition 21.9, physical interpretation of an inconsistent row.

## Implementation notes

A failed reference system has a single row annihilating both D and BT,
hence a common certificate on the whole affine input. After a successful
observation test, the right hand side can vary by an image vector. A
certificate at the computed representative then works at the true input
with the same replies.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith LocalVisibility.Affine
universe r j
variable {K : Type r} [Field K] [DecidableEq K] {n p q k : ℕ}
variable (P : Data K n p q k)

/-- The inconsistent row of the joint system certifies every input in the
translate, using the original unaugmented correction matrix. -/
theorem anchor_dual (h : P.anchor (fieldStrategy K) = none) :
    ∃ ψ, dual P.joint (P.target P.v₀) = some ψ ∧ ψ.comp P.E.D = 0 ∧
      ∀ v ∈ P.F, ψ (P.E.rhs v) ≠ 0 := by
  obtain ⟨ψ, he, hz, hn⟩ := dual_of_failure P.joint (P.target P.v₀)
    (Option.map_eq_none_iff.mp h)
  have hz' (x : Fin p → K) (z : Fin k → K) :
      ψ (P.D *ᵥ x - (P.B * P.T) *ᵥ z) = 0 := by
    have hx := LinearMap.congr_fun hz (Fin.append x z)
    simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply, joint,
      difference_append, LinearMap.zero_apply] using hx
  refine ⟨ψ, he, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    simpa only [Matrix.mulVec_zero, sub_zero] using hz' x 0
  · intro v hv
    obtain ⟨z, rfl⟩ := (P.mem_F_iff v).mp hv
    have hzero : ψ ((P.B * P.T) *ᵥ z) = 0 := by
      simpa only [Matrix.mulVec_zero, zero_sub, map_neg, neg_eq_zero] using hz' 0 z
    rw [point_eq, P.E.rhs_add, map_add]
    change ψ (P.target P.v₀) + ψ (P.B *ᵥ (P.T *ᵥ z)) ≠ 0
    rwa [Matrix.mulVec_mulVec, hzero, add_zero]

variable {J : Type j} [LinearOrder J] (O : Rows K J n) (S : Finset J) (y : J → K)

/-- Under the decision condition the computed dual row detects the
actual right hand side of any input giving the replies. -/
theorem actual_dual (h : P.decisionFailure (fieldStrategy K) O S = none)
    {v} (hv : v ∈ P.F) (hm : O.Matches S y v)
    (hf : P.output (fieldStrategy K) O S y = none) :
    ∃ w ψ, P.representative (fieldStrategy K) O S y = some w ∧
      dual P.D (P.target w) = some ψ ∧ ψ.comp P.E.D = 0 ∧ ψ (P.E.rhs v) ≠ 0 := by
  obtain ⟨w, hw⟩ := P.representative_exists (fieldStrategy K) O S y hv hm
  obtain ⟨ψ, he, hz, hn⟩ := P.output_dual O S y hw hf
  obtain ⟨ha, hb⟩ := P.representative_some _ O S y hw
  obtain ⟨x, hx⟩ := (P.decisionFailure_none_iff _ O S).mp h _
    (P.hidden_sub O S ha hv hb hm)
  have eq : ψ (P.E.rhs w) = ψ (P.E.rhs v) := by
    rw [← sub_eq_zero, ← map_sub, P.E.rhs_sub, ← hx]
    exact LinearMap.congr_fun hz x
  exact ⟨w, ψ, hw, he, hz, eq ▸ hn⟩

/-- The quotient matrix computed in the field procedure gives exactly
the decision kernel condition of (21.5). -/
theorem decisionFailure_iff_quotient :
    P.decisionFailure (fieldStrategy K) O S = none ↔
      ∀ u, P.Hidden O S u → (quotientMatrix P.D * P.B) *ᵥ u = 0 := by
  rw [P.decisionFailure_none_iff]
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  rw [← Matrix.mulVec_mulVec, quotientMatrix_zero_iff]
  rfl

end SHIGURE.Correction.Effective.Data
