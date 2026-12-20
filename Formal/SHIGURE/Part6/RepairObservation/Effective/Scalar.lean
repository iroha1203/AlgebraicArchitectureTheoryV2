import Formal.SHIGURE.Part6.RepairObservation.Effective.Witness
import Formal.SHIGURE.Part6.RepairObservation.Effective.Selected
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot

/-! # Identity correction with no questions

Proposition 21.9, the example separating the two outputs.

## Implementation notes

Both matrices are the one-dimensional identity and the known input
family is the full line. The observation type is empty. The computed
decision succeeds, while the numerical search returns two actual
indistinguishable inputs which have no common correction.
-/

namespace SHIGURE.Correction.Effective.Scalar

open Matrix Smith
universe r
variable (K : Type r) [Field K]

/-- Equation h = v with no restriction on v. -/
abbrev data : Data K 1 1 1 1 := ⟨1, 1, 0, 0, 1⟩

/-- There are no question labels. -/
abbrev rows : Rows K Empty 1 := ⟨0, 0⟩

/-- Every scalar input belongs to the family. -/
theorem mem (v : Fin 1 → K) : v ∈ (data K).F :=
  ((data K).mem_F_iff v).mpr ⟨v, by simp [Data.point]⟩

/-- Every vector is also a hidden direction when the list is empty. -/
theorem hidden (u : Fin 1 → K) : (data K).Hidden (rows K) ∅ u :=
  ⟨((data K).mem_N_iff u).mpr ⟨u, Matrix.one_mulVec _⟩, fun j => j.elim⟩

/-- The unique numerical answer at v is the same v. -/
theorem equation (v x : Fin 1 → K) :
    (data K).E.Valid v (some x) ↔ x = v := by
  change (1 : Mat K 1 1) *ᵥ x = 0 + (1 : Mat K 1 1) *ᵥ v ↔ _
  rw [Matrix.one_mulVec, Matrix.one_mulVec, zero_add]

/-- Solvability is constant. -/
theorem solvable (v : Fin 1 → K) : (data K).E.Solvable v :=
  ⟨v, (equation K v v).mpr rfl⟩

variable [DecidableEq K]

/-- No decision witness exists. -/
theorem decision_passes :
    (data K).decisionFailure (fieldStrategy K) (rows K) ∅ = none :=
  ((data K).decisionFailure_none_iff _ _ _).mpr (fun u _ => ⟨u, rfl⟩)

/-- The actual routine returns a positive decision without questions. -/
theorem decision_true :
    ((data K).output (fieldStrategy K) (rows K) ∅ 0).isSome = true := by
  have hc := ((data K).decisionFailure_none_iff _ _ _).mp (decision_passes K)
  exact ((data K).output_decision _ _ _ 0 hc (mem K 0) (fun j => j.elim)).mpr (solvable K 0)

/-- The direction 1 forces the numerical scan to return a counterexample. -/
theorem numerical_fails :
    ∃ u, (data K).numericalFailure (fieldStrategy K) (rows K) ∅ = some u := by
  cases he : (data K).numericalFailure (fieldStrategy K) (rows K) ∅ with
  | some u => exact ⟨u, rfl⟩
  | none =>
    have hz := ((data K).numericalFailure_none_iff _ _ _).mp he 1 (hidden K 1)
    change (1 : Mat K 1 1) *ᵥ (1 : Fin 1 → K) = 0 at hz
    rw [Matrix.one_mulVec] at hz
    exact (one_ne_zero (congrFun hz 0)).elim

/-- The full search computes a solvable anchor and a displacement giving
two inputs for which even an optional numerical answer cannot be shared. -/
theorem numerical_pair :
    ∃ v u, (data K).numericalWitness (fieldStrategy K) (rows K) ∅ = some (v, u) ∧
      v ∈ (data K).F ∧ v + u ∈ (data K).F ∧
      ¬ ∃ z, (data K).E.Valid v z ∧ (data K).E.Valid (v + u) z := by
  obtain ⟨a, ha⟩ := ((data K).anchor_exists_iff (fieldStrategy K)).mpr
    ⟨0, mem K 0, solvable K 0⟩
  obtain ⟨u, hu⟩ := numerical_fails K
  have hw := (data K).numericalWitness_of_results _ _ _ ha hu
  obtain ⟨hx, hy, _, _, hn⟩ := (data K).numericalWitness_some _ _ _ hw
  exact ⟨_, _, hw, hx, hy, hn⟩

/-- A single exact question reads the scalar input. -/
abbrev readOne : Rows K (Fin 1) 1 := ⟨1, 0⟩

/-- A numerical scan with that question cannot produce the old failure. -/
theorem numerical_passes :
    (data K).numericalFailure (fieldStrategy K) (readOne K) Finset.univ = none := by
  rw [Data.numericalFailure_none_iff]
  intro u hu
  have hz : (readOne K).A *ᵥ u = 0 := by
    funext i
    exact zero_dvd_iff.mp (hu.2 i (Finset.mem_univ _))
  change (1 : Mat K 1 1) *ᵥ u = 0 at hz
  rw [Matrix.one_mulVec] at hz
  rw [hz, map_zero]

/-- The executed procedure now gives the evaluated correction itself. -/
theorem output_exact (v : Fin 1 → K) :
    (data K).output (fieldStrategy K) (readOne K) Finset.univ v = some v := by
  have hm : (readOne K).Matches Finset.univ v v := by
    apply ((readOne K).matches_exact _ (fun _ _ => rfl) _ _).mpr
    exact fun i _ => congrFun (Matrix.one_mulVec v) i
  have hc := ((data K).numericalFailure_none_iff _ _ _).mp (numerical_passes K)
  have hv := (data K).output_numerical (fieldStrategy K) _ _ v hc (mem K v) hm
  cases h : (data K).output (fieldStrategy K) (readOne K) Finset.univ v with
  | none =>
    rw [h] at hv
    exact (hv (solvable K v)).elim
  | some x =>
    rw [h] at hv
    exact congrArg some ((equation K v x).mp hv)

/-- Supplying just the single observed entry computes exactly the same answer. -/
theorem selected_output (v : Fin 1 → K) :
    (data K).onSelected (fieldStrategy K) (readOne K) Finset.univ
      (fun j => v j.val) = some v :=
  ((data K).onSelected_eq _ _ _ v).trans (output_exact K v)

end SHIGURE.Correction.Effective.Scalar
