import Formal.SHIGURE.Part6.RepairObservation.Plans.Dual
import Formal.SHIGURE.Part6.RepairObservation.Plans.Tables

/-! # Dual certificates for executed field programs

## Implementation notes

Proposition 21.9. The returned procedure uses exactly its reported list.
A negative result of its interpreter determines the output of the selected
decoder on the recorded history. From that history alone, the consistency
test computes a functional on the original equation space.
-/

namespace SHIGURE

open Matrix Smith Query Query.Decision Query.Enumeration LocalVisibility.Affine

universe r j u w z

/-- Recover the actual decoder result from execution of the compiled
procedure, even when many outputs are valid at the same input. -/
theorem Query.Enumeration.Decodes.executed {U : Type u} {J : Type j} [DecidableEq J]
    {A : J → Type w} {Z : Type z} {q : ∀ j, U → A j} {valid : U → Z → Prop}
    {oracle : Decoder A Z} {cols js : List J} {r : Rule A Z}
    (h : Decodes q valid oracle) (g : generate oracle cols = some (js, r))
    (x : U) {out : Z} (e : execute r (fun j => q j x) [] js.length = some out) :
    ∃ d, oracle js = some d ∧ d (record q x js) = some out := by
  obtain ⟨d, hd, rfl⟩ := generated g
  obtain ⟨v, hv, _⟩ := h.sound js d hd x
  exact ⟨d, hd, hv.trans ((execute_plan hv).symm.trans e)⟩

namespace Correction.Effective

variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ}
  {J : Type j} [DecidableEq J] (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
  (L : Mat K l n) (s : Fin l → K) (A : Matrix J (Fin n) K)
variable (cols : List J) (all : ∀ j, j ∈ cols)

local notation "Q" => ask (inputs L s) (probes A)
local notation "E" => problem D B b

/-- Read an inconsistency row from the same replies as the program. -/
def tableDual (all : ∀ j, j ∈ cols) (js : List J) (h : History (fun _ : J => K)) :
    Option ((Fin q → K) →ₗ[K] K) :=
  letI := tableOrder cols all
  (known D B b L s).bind fun P => P.historyDual A js h

/-- A negative numerical answer gives a computed dual obstruction on
the actual input to the original problem. -/
theorem solveNumerical_dual {js r}
    (h : solveNumerical D B b L s A cols all = .inr (js, r)) (v : inputs L s)
    (hf : execute r (fun j => probes A j v.val) [] js.length = some none) :
    ∃ ψ, tableDual D B b L s A cols all js (record Q v js) = some ψ ∧
      ψ.comp (E).D = 0 ∧ ψ ((E).rhs v.val) ≠ 0 := by
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  have g : generate (fieldNumerical D B b L s A) cols = some (js, r) :=
    (outcome_positive _ _ _ _).mp h
  obtain ⟨d, hd, he⟩ := (fieldNumerical_decodes D B b L s A).executed g v hf
  cases hk : known D B b L s with
  | none => exact ((known_none_iff _ _ _ _ _).mp hk ⟨v.val, v.property⟩).elim
  | some P =>
    have w : v.val ∈ P.F := by rw [(known_some _ _ _ _ _ hk).2.2.2.2]; exact v.property
    rw [(field_of_known D B b L s A hk).2] at hd
    rw [show (E) = P.E from (known_equation _ _ _ _ _ hk).symm]
    simp only [tableDual, hk, Option.bind_some]
    exact P.historyDual_numerical A js hd ⟨v.val, w⟩ he

/-- The decision procedure supplies the same guarantee from a negative
Boolean answer, without requiring the stronger numerical kernel test. -/
theorem solveDecision_dual {js r}
    (h : solveDecision D B b L s A cols all = .inr (js, r)) (v : inputs L s)
    (hf : execute r (fun j => probes A j v.val) [] js.length = some false) :
    ∃ ψ, tableDual D B b L s A cols all js (record Q v js) = some ψ ∧
      ψ.comp (E).D = 0 ∧ ψ ((E).rhs v.val) ≠ 0 := by
  letI := tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  have g : generate (fieldDecision D B b L s A) cols = some (js, r) :=
    (outcome_positive _ _ _ _).mp h
  obtain ⟨d, hd, he⟩ := (fieldDecision_decodes D B b L s A).executed g v hf
  cases hk : known D B b L s with
  | none => exact ((known_none_iff _ _ _ _ _).mp hk ⟨v.val, v.property⟩).elim
  | some P =>
    have w : v.val ∈ P.F := by rw [(known_some _ _ _ _ _ hk).2.2.2.2]; exact v.property
    rw [(field_of_known D B b L s A hk).1] at hd
    rw [show (E) = P.E from (known_equation _ _ _ _ _ hk).symm]
    simp only [tableDual, hk, Option.bind_some]
    exact P.historyDual_decision A js hd ⟨v.val, w⟩ he

end Correction.Effective
end SHIGURE
