import Formal.SHIGURE.Part6.RepairObservation.Network.NativeProbes
import Formal.SHIGURE.Part6.RepairObservation.Network.Spaces
import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionFailure
import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionRepair

/-! # Deciding repairability from the operations of (21.2)

## Implementation notes

Proposition 21.9. Instantiate the general theorem at the native tower
of Construction 21.1. The replies evaluate the selected operations and
the comparison arrows on states, or read the parameters. The proof
that the solver uses the same rows is by induction on these expressions.
No realization or equality of replies is an extra hypothesis here.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver AffineTower CategoryTheory Freeze Space
universe u p v w t r s
variable {k : Type u} [Field k] {P : Type p} [AddCommGroup P] [Module k P]
  {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  (D : Primitives k P A K)
  (L : Edge V → A ≃ᵃ[k] A) (B : Layout K)
  (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))
  (fixed : ∀ f ∈ B.P.faces, D.delta 0 f = 0)
  (pasted : tripleMap D.M K D.c₀ = 0)
  (S : Set B.Candidate) {l d g : ℕ}
  (a : D.input B.P ≃ₗ[k] (Fin l → k))
  (b : edges B (R := selection L (D.ref 0)) k S ≃ₗ[k] (Fin d → k))
  (c : G2 k B.P (selection L (D.ref 0)) ≃ₗ[k] (Fin g → k))

local notation "𝓕" => D.family L B.P align
local notation "𝓒" => D.coefficient L B.P
local notation "hρ" => D.lin L B.P align
local notation "h₀" => D.family_fixed L B.P align fixed pasted
local notation "hδ" => D.affine L B.P align
local notation "𝓔" => InputFamily.correctionProblem (𝓕) B k hρ 𝓒 h₀ hδ S
open Query.Decision

variable {I J : Type*} [AddCommGroup I] [Module k I] {n : ℕ}
  (i : I ≃ₗ[k] (Fin n → k)) (known : D.input B.P →ₗ[k] I) (s : I)
  (q : J → Probe k P A K) [DecidableEq k] [DecidableEq J]
  {cols : List J} (all : ∀ j, j ∈ cols)

local notation "rows" => (fun (j : J) => D.query B.P (q j))
local notation "read" => (fun (j : J) (v : {v : D.input B.P // known v = s}) =>
  D.nativeRead L align (Subtype.val (Subtype.val v)) (q j))
local notation "valid" => (fun (v : {v : D.input B.P // known v = s}) (z : Bool) =>
  z = true ↔ Nonempty (Repair (InputFamily.frame (𝓕) (Subtype.val v)) B S))
local notation "solver" =>
  Correction.solveDecisionInCoordinates (𝓔) a b c i known s rows cols all

/-- The generated Boolean rule attains the optimal worst count for
the actual native readings and actual repairs in the affine network. -/
theorem native_decision_optimal {js : List J} {rule : Rule (fun _ : J => k) Bool}
    (plan : solver = .inr (js, rule)) :
    Correct read valid rule ∧ worstCount read rule = js.length ∧
      worstCount read rule = adaptiveCount read valid := by
  exact (𝓕).generated_decision_optimal B k hρ (D.same L B.P align) 𝓒 h₀ hδ S
    a b c i known s rows all id read (fun j v => D.native_query L B.P align q v.val j)
    plan Function.surjective_id

/-- The returned pair agrees on all permitted primitive readings.
The actual repair groupoid is inhabited at just one of the two inputs,
excluding every correct adaptive rule for these readings. -/
theorem native_decision_failure {x u : D.input B.P} (plan : solver = .inl (x, u)) :
    known x = s ∧ known u = 0 ∧ known (x + u) = s ∧
      (∀ j, D.nativeRead L align (x + u).val (q j) = D.nativeRead L align x.val (q j)) ∧
      Nonempty (Repair ((𝓕).frame x) B S) ∧ ¬ Nonempty (Repair ((𝓕).frame (x + u)) B S) ∧
      ¬ ∃ r, Correct read valid r := by
  obtain ⟨hx, hu, hxu, eq, yes, no⟩ := (𝓕).rejected_decision_pair B k hρ
    (D.same L B.P align) 𝓒 h₀ hδ S a b c i known s rows all plan
  refine ⟨hx, hu, hxu, fun j => ?_, yes, no, ?_⟩
  · rw [D.native_query L B.P align q (x + u), D.native_query L B.P align q x]
    exact eq j
  · exact ((𝓕).rejected_decision_no_rule B k hρ (D.same L B.P align) 𝓒 h₀ hδ S
      a b c i known s rows all id read (fun j v => D.native_query L B.P align q v.val j)
      plan Function.surjective_id).2

end SHIGURE.Ariadne.Network.Primitives
