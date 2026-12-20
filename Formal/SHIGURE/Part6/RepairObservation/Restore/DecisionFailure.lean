import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionPair
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native

/-! # Indistinguishable frames with different repairability

## Implementation notes

Proposition 21.9(3) returns the point x and the displacement u in the
original coordinates. At x a repair object exists, while at x + u
even existence fails. Lift just these two points through the input
representation and replay any proposed procedure on their replies.
This argument is independent of how representatives are chosen.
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

local notation "answers" => (fun w (z : Bool) =>
  z = true ↔ Nonempty (Repair (F.frame (Subtype.val (input w))) L S))
variable {x u : P}

include same

/-- Proposition 21.9. The decoded counterexample belongs to the same
known fiber and separates existence of the original repairs. -/
theorem rejected_decision_pair
    (plan : (A).solveDecisionInCoordinates a b c i known s query cols all = .inl (x, u)) :
    known x = s ∧ known u = 0 ∧ known (x + u) = s ∧
      (∀ j, query j (x + u) = query j x) ∧ Nonempty (Repair (F.frame x) L S) ∧
      ¬ Nonempty (Repair (F.frame (x + u)) L S) := by
  obtain ⟨hx, hu, hxu, eq, yes, no, _⟩ :=
    (A).solveDecisionInCoordinates_failure a b c i known s query cols all plan
  exact ⟨hx, hu, hxu, eq, (F.repair_iff L k lin same C fixed aff S x).mpr yes,
    (F.repair_iff L k lin same C fixed aff S (x + u)).not.mpr no⟩

include reply in
/-- Every covering representation contains records of the computed
pair with identical replies. No adaptive procedure correctly decides
existence of actual repairs on all the records. -/
theorem rejected_decision_no_rule
    (plan : (A).solveDecisionInCoordinates a b c i known s query cols all = .inl (x, u))
    (cover : Function.Surjective input) :
    (∃ w w' : W, (input w).val = x ∧ (input w').val = x + u ∧
      (∀ j, read j w' = read j w) ∧ Nonempty (Repair (F.frame (input w).val) L S) ∧
      ¬ Nonempty (Repair (F.frame (input w').val) L S)) ∧
      ¬ ∃ r, Correct read answers r := by
  obtain ⟨hx, _, hxu, eq, yes, no⟩ :=
    F.rejected_decision_pair L k lin same C fixed aff S a b c i known s query all plan
  obtain ⟨w, hw⟩ := cover ⟨x, hx⟩
  obtain ⟨w', hw'⟩ := cover ⟨x + u, hxu⟩
  have agree (j : J) : read j w' = read j w := by
    rw [reply, reply, hw, hw']
    exact eq j
  have ok : Nonempty (Repair (F.frame (input w).val) L S) := by
    rw [hw]
    exact yes
  have bad : ¬ Nonempty (Repair (F.frame (input w').val) L S) := by
    rw [hw']
    exact no
  refine ⟨⟨w, w', congrArg Subtype.val hw, congrArg Subtype.val hw', agree, ok, bad⟩, ?_⟩
  exact no_correct_of_indistinguishable (x := w) (y := w') (fun j => (agree j).symm)
    (fun _ h h' => bad (h'.mp (h.mpr ok)))

end SHIGURE.Ariadne.InputFamily
