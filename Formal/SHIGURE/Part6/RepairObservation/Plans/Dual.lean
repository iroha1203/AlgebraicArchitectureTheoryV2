import Formal.SHIGURE.Part6.RepairObservation.Effective.Failure
import Formal.SHIGURE.Part6.RepairObservation.Plans.Branches

/-! # A dual row computed from a history

## Implementation notes

Proposition 21.9. An inconsistent joint system supplies a single row
working over the entire input fiber. With an anchor, solve the selected
observation equations first and extract a row at the resulting
representative. Its value is unchanged on the actual observation fiber
even for the weaker of the two kernel tests.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration

universe r j
variable {K : Type r} [Field K] [DecidableEq K] {n p q k : ℕ}
  {J : Type j} [LinearOrder J] (P : Data K n p q k) (A : Matrix J (Fin n) K)
variable (js : List J)

local notation "σ" => fieldStrategy K
local notation "O" => linearRows A
local notation "Q" => ask P.F (probes A)

/-- Recover an inconsistency row using only already observed entries. -/
def historyDual (h : History (fun _ : J => K)) : Option ((Fin q → K) →ₗ[K] K) :=
  match P.anchor σ with
  | none => dual P.joint (P.target P.v₀)
  | some _ =>
    (P.representative σ O js.toFinset (replies (fun _ => id) h)).bind
      fun w => dual P.D (P.target w)

/-- On the uniformly insoluble branch the same dual row certifies
the original equation at every input without evaluating a question. -/
theorem historyDual_uniform (h : P.anchor σ = none) (v : P.F) :
    ∃ ψ, P.historyDual A js (record Q v js) = some ψ ∧
      ψ.comp P.E.D = 0 ∧ ψ (P.E.rhs v.val) ≠ 0 := by
  obtain ⟨ψ, e, hz, hn⟩ := P.anchor_dual h
  exact ⟨ψ, by rw [historyDual, h]; exact e, hz, hn v.val v.property⟩

/-- A row from a passing schedule which finds no solution certifies
the actual input, not only the representative used by the algorithm. -/
theorem historyDual_selected (ha : ∃ a, P.anchor σ = some a)
    (hc : P.decisionFailure σ O js.toFinset = none) (v : P.F)
    (hf : P.output σ O js.toFinset (replies (fun _ => id) (record Q v js)) = none) :
    ∃ ψ, P.historyDual A js (record Q v js) = some ψ ∧
      ψ.comp P.E.D = 0 ∧ ψ (P.E.rhs v.val) ≠ 0 := by
  obtain ⟨a, he⟩ := ha
  have hm : (O).Matches js.toFinset (replies (fun _ => id) (record Q v js)) v.val := by
    intro j hj
    rw [replies_record _ Q v js hj]
    change _ ∣ (A *ᵥ v.val) j - (A *ᵥ v.val) j
    rw [sub_self]
    exact dvd_zero _
  obtain ⟨w, ψ, hw, hd, hz, hn⟩ := P.actual_dual O _ _ hc v.property hm hf
  refine ⟨ψ, ?_, hz, hn⟩
  simp only [historyDual, he, hw, Option.bind_some]
  exact hd

/-- A computed negative decision comes with a computable dual row. -/
theorem historyDual_decision {d} (hd : P.decisionDecoder σ O (fun _ => id) js = some d)
    (v : P.F) (hf : d (record Q v js) = some false) :
    ∃ ψ, P.historyDual A js (record Q v js) = some ψ ∧
      ψ.comp P.E.D = 0 ∧ ψ (P.E.rhs v.val) ≠ 0 := by
  cases e : P.anchor σ with
  | none => exact P.historyDual_uniform A js e v
  | some a =>
    obtain ⟨h, rfl⟩ := fromScan_selected e hd
    apply P.historyDual_selected A js ⟨a, e⟩ h v
    exact Option.not_isSome_iff_eq_none.mp (by
      intro yes
      have no := Option.some.inj hf
      cases yes.symm.trans no)

/-- A failure answer in the numerical problem has the same certificate. -/
theorem historyDual_numerical {d}
    (hd : P.numericalDecoder σ O (fun _ => id) js = some d)
    (v : P.F) (hf : d (record Q v js) = some none) :
    ∃ ψ, P.historyDual A js (record Q v js) = some ψ ∧
      ψ.comp P.E.D = 0 ∧ ψ (P.E.rhs v.val) ≠ 0 := by
  cases e : P.anchor σ with
  | none => exact P.historyDual_uniform A js e v
  | some a =>
    obtain ⟨h, rfl⟩ := fromScan_selected e hd
    have hc : P.decisionFailure σ O js.toFinset = none := by
      rw [P.decisionFailure_none_iff]
      intro u hu
      rw [(P.numericalFailure_none_iff _ _ _).mp h u hu]
      exact Submodule.zero_mem _
    exact P.historyDual_selected A js ⟨a, e⟩ hc v (Option.some.inj hf)

end SHIGURE.Correction.Effective.Data
