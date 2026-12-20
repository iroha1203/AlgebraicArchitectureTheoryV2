import Formal.SHIGURE.Part6.RepairObservation.Restore.ZeroPlans
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native

/-! # Zero observations for uniform impossibility on the actual family

## Implementation notes

Proposition 21.9. A failed joint search in finite coordinates rules
out an actual repair at every known input. This implies both adaptive
optima vanish on any type of records of such inputs, independently of
how the observations are made or whether the records cover the fiber.
The result includes the empty family and has a converse for the full
family at the level of the joint search.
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
  [DecidableEq k]

include same

/-- The joint solve fails exactly when the original repair groupoid
is empty for every input satisfying the known data. -/
theorem findSolvableInCoordinates_none_iff :
    (A).findSolvableInCoordinates a b c i known s = none ↔
      ∀ v : {v // known v = s}, ¬ Nonempty (Repair (F.frame v.val) L S) := by
  rw [Correction.findSolvableInCoordinates_none_iff]
  exact forall_congr' fun v => (F.repair_iff L k lin same C fixed aff S v.val).not.symm

/-- A computed failure permits both a constant negative decision and
a constant failure output in original coordinates. Neither procedure
makes any observation on any record. -/
theorem actual_impossible_zero {W : Type*} (input : W → {v // known v = s})
    (read : J → W → k) (h : (A).findSolvableInCoordinates a b c i known s = none) :
    adaptiveCount read (fun w (z : Bool) =>
      z = true ↔ Nonempty (Repair (F.frame (input w).val) L S)) = 0 ∧
    adaptiveCount read (fun w => (A).Valid (input w).val) = 0 := by
  have no := (F.findSolvableInCoordinates_none_iff L k lin same C fixed aff S
    a b c i known s).mp h
  have bad := (Correction.findSolvableInCoordinates_none_iff _ _ _ _ _ _ _).mp h
  exact ⟨adaptiveCount_zero read false (fun w => iff_of_false Bool.false_ne_true (no (input w))),
    adaptiveCount_zero read none (fun w => bad (input w))⟩

end SHIGURE.Ariadne.InputFamily
