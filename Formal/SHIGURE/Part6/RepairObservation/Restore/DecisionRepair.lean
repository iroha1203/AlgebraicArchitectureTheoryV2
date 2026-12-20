import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionCoordinates
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native

/-! # Deciding whether the original frame can be repaired

## Implementation notes

Proposition 21.9 applied to Construction 21.1. Input records can have
several representations, or include data irrelevant to the permitted
questions. A single run needs only equality of the scalar readings.
For the lower bound the representation must cover the known fiber.
Proposition 21.2 relates the Boolean answer to actual repair objects
with their lifts and support constraints.
-/

namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver Freeze Space
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) {l d g : ℕ}
  (a : P ≃ₗ[k] (Fin l → k))
  (b : (edges L (R := F.op 0) k S) ≃ₗ[k] (Fin d → k))
  (c : (G2 k L.P (F.op 0)) ≃ₗ[k] (Fin g → k))

local notation "A" => F.correctionProblem L k lin C fixed aff S
open Query.Decision

variable {I J : Type*} [AddCommGroup I] [Module k I] {t : ℕ}
  (i : I ≃ₗ[k] (Fin t → k)) (known : P →ₗ[k] I) (s : I)
  (query : J → P →ₗ[k] k) [DecidableEq k] [DecidableEq J]
  {cols : List J} (all : ∀ j, j ∈ cols)
  {W : Type*} (input : W → {v // known v = s}) (read : J → W → k)
  (reply : ∀ j w, read j w = query j (input w).val)

local notation "Q" => (fun j (x : {v // known v = s}) => query j (Subtype.val x))
local notation "answers" => (fun w (z : Bool) =>
  z = true ↔ Nonempty (Repair (F.frame (Subtype.val (input w))) L S))

variable {js : List J} {rule : Rule (fun _ : J => k) Bool}

include same reply

/-- Proposition 21.9. The returned Boolean program decides actual
repairability from the supplied replies with its advertised budget. -/
theorem generated_decision_runs
    (plan : (A).solveDecisionInCoordinates a b c i known s query cols all = .inr (js, rule))
    (w : W) :
    ∃ z, Runs read rule w [] js z ∧
      execute rule (fun j => read j w) [] js.length = some z ∧
      (z = true ↔ Nonempty (Repair (F.frame (input w).val) L S)) := by
  obtain ⟨z, run, _, valid⟩ :=
    (A).solveDecisionInCoordinates_runs a b c i known s query cols all plan (input w)
  have step := (runs_on_input_iff (q := Q) (p := read) input reply rule w [] js z).mpr run
  exact ⟨z, step, step.execute_eq le_rfl,
    Iff.trans valid (F.repair_iff L k lin same C fixed aff S (input w).val).symm⟩

/-- No correct adaptive rule for existence of an actual repair on
a covering input type improves the generated worst count. -/
theorem generated_decision_optimal
    (plan : (A).solveDecisionInCoordinates a b c i known s query cols all = .inr (js, rule))
    (cover : Function.Surjective input) :
    Correct read answers rule ∧ worstCount read rule = js.length ∧
      worstCount read rule = adaptiveCount read answers := by
  obtain ⟨ok, budget, opt⟩ :=
    (A).solveDecisionInCoordinates_optimal a b c i known s query cols all plan
  let valid := fun x : {v // known v = s} => (A).Decision x.val
  have comp : answers = fun w => valid (input w) :=
    funext fun w => funext fun _ => propext
      (iff_congr Iff.rfl (F.repair_iff L k lin same C fixed aff S (input w).val))
  have cost : worstCount read rule = worstCount Q rule :=
    worst_on_input (q := Q) (p := read) input reply cover rule (fun qs => (qs.length : ℕ∞))
  have best : adaptiveCount read (fun w => valid (input w)) = adaptiveCount Q valid :=
    adaptive_on_input (q := Q) (p := read) input reply cover valid (fun qs => (qs.length : ℕ∞))
  rw [comp]
  exact ⟨(correct_on_input_iff (q := Q) (p := read) input reply cover valid rule).mpr ok,
    cost.trans budget, cost.trans (opt.trans best.symm)⟩

end SHIGURE.Ariadne.InputFamily
