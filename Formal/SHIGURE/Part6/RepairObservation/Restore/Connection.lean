import Formal.SHIGURE.Part6.RepairObservation.Restore.Decoder
import Formal.SHIGURE.Part6.RepairObservation.Restore.Result

/-! # From an optimal numerical plan to actual operations

Proposition 21.9(4), with the generated history rule of steps 1–3.

## Implementation notes

The execution function takes an answer oracle and the actual base arrows
as separate arguments. Only the former is passed to the numerical rule.
The outer option indicates whether the query budget sufficed. The inner
option retains the genuine failure tag of (21.4). The correctness theorem
identifies these results with arbitrary repairs in the original tower.
-/

namespace SHIGURE.Ariadne.Selection
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (R : Selection p q X)
open Query.Decision

variable (L : Layout K) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (S : Set L.Candidate) {d : ℕ} (b : edges L (R := R) k S ≃ₗ[k] (Fin d → k))
  {J : Type*} {T : J → Type*} (rule : Rule T (Option (Fin d → k)))
  (answer : ∀ j, T j) (budget : ℕ)

/-- First run the numerical rule, then use the supplied reference
operations on the successful branch. No parameter value is requested. -/
def executeAction (base : Operations X) : Option (Option (Operations X)) :=
  (execute rule answer [] budget).map fun z =>
    z.map fun x => R.applyCoordinates L k S b x base

/-- The execution budget counts just the questions for the numerical answer. -/
theorem executeAction_of_answer {z} (done : execute rule answer [] budget = some z)
    (base : Operations X) :
    R.executeAction L k S b rule answer budget base =
      some (z.map fun x => R.applyCoordinates L k S b x base) := by
  rw [executeAction, done, Option.map_some]

end SHIGURE.Ariadne.Selection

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
local notation "M" => Correction.inCoordinates (A) a b c
open Query.Decision

local notation "output" => F.restoreOutput L k lin same C fixed aff S a b c
variable {I J : Type*} [AddCommGroup I] [Module k I] {t : ℕ}
  (i : I ≃ₗ[k] (Fin t → k)) (known : P →ₗ[k] I) (s : I)
  (query : J → P →ₗ[k] k) [DecidableEq k] [DecidableEq J]
  {cols : List J} (all : ∀ j, j ∈ cols)
  {js : List J} {rule : Rule (fun _ : J => k) (Option (Fin d → k))}

/-- Proposition 21.9. For every actual input the generated schedule
returns a valid numerical answer and its postcomposition produces exactly
the repair determined by the answer. Impossibility rules out every lift. -/
theorem generated_restores
    (plan : (A).solveInCoordinates a b c i known s query cols all = .inr (js, rule))
    (v : {v // known v = s}) :
    ∃ z, Runs (fun j (u : {u // known u = s}) => query j u.val) rule v [] js z ∧
      execute rule (fun j => query j v.val) [] js.length = some z ∧
      ∃ hz : (M).Valid (a v.val) z,
        (F.op 0).executeAction L k S b rule (fun j => query j v.val) js.length
          (F.op v.val).base = some ((output v.val z hz).map Repair.op) ∧
        (output v.val z hz = none ↔ ¬ Nonempty (Repair (F.frame v.val) L S)) ∧
        ∀ R : Repair (F.frame v.val) L S, output v.val z hz = some R ↔
          z = some (b ⟨R.coord, R.admissible⟩) := by
  obtain ⟨z, runs, done, hz⟩ :=
    (A).solveInCoordinates_runs a b c i known s query cols all plan v
  refine ⟨z, runs, done, hz, ?_,
    F.restoreOutput_none_iff L k lin same C fixed aff S a b c v.val z hz,
    F.restoreOutput_some_iff L k lin same C fixed aff S a b c v.val z hz⟩
  rw [F.restoreOutput_op]
  exact (F.op 0).executeAction_of_answer L k S b rule _ _ done _

end SHIGURE.Ariadne.InputFamily
