import Formal.SHIGURE.Part6.RepairObservation.Restore.Decoder
import Formal.SHIGURE.Part6.RepairObservation.Plans.Certificate
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native

/-! # Reading the computed dual row on actual relative faces

Proposition 21.9 and Theorem 21.3.

## Implementation notes

Use only the history of the questions actually scheduled. Compose
the computed dual row with the forward chart of the face module.
Replaying the same history forces the very same row at every
indistinguishable input. Thus even to certify impossibility on the
whole observation fiber we need no extra inquiries.
-/

namespace SHIGURE.Correction
open Query.Decision Effective

variable {k X H Y I J : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  [AddCommGroup I] [Module k I] {n d t l : ℕ}
  (E : Correction k X H Y) (a : X ≃ₗ[k] (Fin n → k))
  (b : H ≃ₗ[k] (Fin d → k)) (c : Y ≃ₗ[k] (Fin t → k))
  (i : I ≃ₗ[k] (Fin l → k)) (L : X →ₗ[k] I) (s : I) (query : J → X →ₗ[k] k)
  [DecidableEq k] [DecidableEq J] (cols : List J) (all : ∀ j, j ∈ cols)

/-- The saved inconsistency row, applied to the original face space.
The history argument contains only scalar replies at named entries. -/
def coordinateDual (all : ∀ j, j ∈ cols) (js : List J) (h : History (fun _ : J => k)) :
    Option (Module.Dual k Y) :=
  (tableDual (coordinateMatrix b c E.D) (coordinateMatrix a c E.B) (c E.b)
    (coordinateMatrix a i L) (i s) (coordinateRows a query) cols all js h).map
    fun ψ => ψ.comp c.toLinearMap

local notation "Q" => (fun j (v : {v // L v = s}) => query j (Subtype.val v))
local notation "χ" => E.coordinateDual a b c i L s query cols all

variable {js : List J} {rule : Rule (fun _ : J => k) (Option (Fin d → k))}
  (plan : E.solveInCoordinates a b c i L s query cols all = .inr (js, rule))
  (v : {v // L v = s})
  (fail : execute rule (fun j => query j v.val) [] js.length = some none)

include plan fail

/-- On an impossible input the generated plan yields dual evidence
for the signed defect of this input in the original space. -/
theorem solveInCoordinates_dual :
    ∃ ψ, χ js (record Q v js) = some ψ ∧ ψ.comp E.D = 0 ∧ ψ (E.rhs v.val) ≠ 0 := by
  let w := coordinateInputs a i L s v
  have replies : (fun j => probes (coordinateRows a query) j w.val) =
      fun j => query j v.val :=
    funext (coordinateInputs_probe a i L s query v)
  have hf : execute rule (fun j => probes (coordinateRows a query) j w.val) [] js.length =
      some none := by rw [replies, fail]
  obtain ⟨ψ, row, hz, hn⟩ :=
    solveNumerical_dual _ _ _ _ _ _ cols all plan w hf
  have same : record (ask (inputs (coordinateMatrix a i L) (i s))
      (probes (coordinateRows a query))) w js = record Q v js := by
    apply congrArg List.reverse
    apply congrArg (fun f => js.map f)
    exact funext fun j => congrArg (Sigma.mk j) (congrFun replies j)
  rw [same] at row
  refine ⟨ψ.comp c.toLinearMap, ?_, E.dual_inCoordinates a b c v.val ψ hz hn⟩
  rw [coordinateDual, row, Option.map_some]

/-- The very same computed row is a certificate simultaneously for
every input with these observed replies, even on the uniform branch. -/
theorem solveInCoordinates_dual_fiber :
    ∃ ψ, χ js (record Q v js) = some ψ ∧ ψ.comp E.D = 0 ∧
      ∀ u : {v // L v = s}, (∀ j ∈ js, query j v.val = query j u.val) →
        ψ (E.rhs u.val) ≠ 0 := by
  obtain ⟨ψ, row, hz, _⟩ := E.solveInCoordinates_dual a b c i L s query cols all plan v fail
  obtain ⟨z, run, done, _⟩ := E.solveInCoordinates_runs a b c i L s query cols all plan v
  have eq := Option.some.inj (done.symm.trans fail)
  subst z
  refine ⟨ψ, row, hz, fun u agree => ?_⟩
  have hf := (run.replay (y := u) agree).execute_eq (Nat.le_refl _)
  obtain ⟨ψ', result, _, hn⟩ :=
    E.solveInCoordinates_dual a b c i L s query cols all plan u hf
  have same : record Q v js = record Q u js := record_eq_iff.mpr agree
  rw [← same] at result
  cases Option.some.inj (row.symm.trans result)
  exact hn

end SHIGURE.Correction

namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver Freeze Space Query.Decision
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
variable {I J : Type*} [AddCommGroup I] [Module k I] {t : ℕ}
  (i : I ≃ₗ[k] (Fin t → k)) (known : P →ₗ[k] I) (s : I)
  (query : J → P →ₗ[k] k) [DecidableEq k] [DecidableEq J]
  {cols : List J} (all : ∀ j, j ∈ cols)
  {js : List J} {rule : Rule (fun _ : J => k) (Option (Fin d → k))}

include same in
/-- Theorem 21.3 for a plan of Proposition 21.9. Absence of an actual
repair is equivalent to obtaining a dual row annihilating the original
scoped differential and detecting every defect in this observation fiber. -/
theorem generated_dual_iff
    (plan : (A).solveInCoordinates a b c i known s query cols all = .inr (js, rule))
    (v : {v // known v = s}) :
    ¬ Nonempty (Repair (F.frame v.val) L S) ↔
      ∃ ψ : Module.Dual k (G2 k L.P (F.op 0)),
        (A).coordinateDual a b c i known s query cols all js
          (record (fun j (u : {u // known u = s}) => query j u.val) v js) = some ψ ∧
        ψ.comp (edgeD L k lin S) = 0 ∧
        ∀ u : {u // known u = s}, (∀ j ∈ js, query j v.val = query j u.val) →
          ψ (F.rhs L k C fixed aff u.val) ≠ 0 := by
  constructor
  · intro impossible
    obtain ⟨z, _, done, valid⟩ :=
      (A).solveInCoordinates_runs a b c i known s query cols all plan v
    cases z with
    | none =>
      exact (A).solveInCoordinates_dual_fiber a b c i known s query cols all plan v done
    | some x =>
      apply False.elim
      apply impossible
      exact (F.repair_iff L k lin same C fixed aff S v.val).mpr
        ⟨b.symm x, ((A).equation_inCoordinates_iff a b c v.val x).mp valid⟩
  · rintro ⟨ψ, _, hz, hn⟩
    exact (F.no_repair_iff L k lin same C fixed aff S v.val).mpr
      ⟨ψ, hz, hn v fun _ _ => rfl⟩

end SHIGURE.Ariadne.InputFamily
