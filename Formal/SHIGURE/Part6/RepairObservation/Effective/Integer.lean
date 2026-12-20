import Formal.SHIGURE.Part6.RepairObservation.Effective.Witness
import Formal.SHIGURE.Part6.RepairObservation.Effective.Output
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerForm

/-! # An integral calculation with redundant input generators

Theorem 21.25, tests for exact and residue questions.

## Implementation notes

Two equal columns generate the full integer line. In the equation 2h = v
one question reads parity and one reads v itself. The two tests already
differ on parity. Including the exact reading also makes inconsistent
reply vectors possible.
-/

namespace SHIGURE.Correction.Effective.Integer

open Matrix Smith

/-- Twice the correction must equal the input. -/
abbrev data : Data ℤ 1 1 1 2 :=
  ⟨Matrix.of fun _ _ => 2, 1, 0, 0, Matrix.of fun _ _ => 1⟩

/-- The first label reads parity and the second reads the integer. -/
abbrev rows : Rows ℤ Bool 1 := ⟨Matrix.of fun _ _ => 1, fun j => if j then 0 else 2⟩

/-- The two different parameter columns are equal after projection. -/
theorem redundant : ¬ Function.Injective data.T.mulVec := by
  intro h
  have e : (Pi.single 0 1 : Fin 2 → ℤ) = Pi.single 1 1 := by
    apply h
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    rfl
  simpa using congrFun e 0

/-- The first column alone already generates every possible direction. -/
theorem direction (u : Fin 1 → ℤ) : u ∈ data.N := by
  refine (data.mem_N_iff u).mpr ⟨Pi.single 0 (u 0), ?_⟩
  funext i
  rw [Subsingleton.elim i 0, Matrix.mulVec_single]
  simp

/-- Both rows read the same input coordinate before reduction. -/
theorem observed (j : Bool) (v : Fin 1 → ℤ) : (rows.A *ᵥ v) j = v 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Image membership is precisely evenness of the input direction. -/
theorem image (u : Fin 1 → ℤ) : data.E.B u ∈ LinearMap.range data.E.D ↔ 2 ∣ u 0 := by
  change (∃ h, data.D *ᵥ h = (1 : Mat ℤ 1 1) *ᵥ u) ↔ _
  rw [Matrix.one_mulVec]
  constructor
  · rintro ⟨h, rfl⟩
    simp [Matrix.mulVec, dotProduct]
  · rintro ⟨h, hh⟩
    refine ⟨fun _ => h, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    simpa [data, Matrix.mulVec, dotProduct] using hh.symm

/-- The same two integer values agree modulo two and disagree exactly.
This tests both signs of the reply predicate on the original values. -/
theorem match_pair :
    rows.Matches {false} 0 (fun _ => 2) ∧ ¬ rows.Matches {true} 0 (fun _ => 2) := by
  constructor
  · intro j hj
    rw [Finset.mem_singleton.mp hj, observed, Pi.zero_apply, sub_zero]
    exact dvd_refl _
  · intro h
    have hz := h true (Finset.mem_singleton_self _)
    rw [observed, Pi.zero_apply, sub_zero] at hz
    exact (by decide : ¬ (0 : ℤ) ∣ 2) hz

/-- A displacement of two is silent for the parity question, and it
changes the reply to the exact question. -/
theorem silent_pair :
    rows.Silent {false} (fun _ => 2) ∧ ¬ rows.Silent {true} (fun _ => 2) := by
  have he : rows.A *ᵥ (0 : Fin 1 → ℤ) = 0 := Matrix.mulVec_zero _
  have eq (S : Finset Bool) :
      rows.Matches S 0 (fun _ => 2) ↔ rows.Silent S (fun _ => 2) := by
    simpa only [he, sub_zero] using rows.matches_iff S (fun _ => 2) 0
  exact ⟨(eq _).mp match_pair.1, fun h => match_pair.2 ((eq _).mpr h)⟩

/-- The displacement is allowed by the input lattice. Only the exact
question rules it out of the hidden module. -/
theorem hidden_pair :
    data.Hidden rows {false} (fun _ => 2) ∧ ¬ data.Hidden rows {true} (fun _ => 2) :=
  ⟨⟨direction _, silent_pair.1⟩, fun h => silent_pair.2 h.2⟩

/-- The finite generator scan certifies parity for decisions. -/
theorem parity_decision : data.decisionFailure integerStrategy rows {false} = none := by
  rw [Data.decisionFailure_none_iff]
  intro u hu
  have hm := hu.2 false (Finset.mem_singleton_self _)
  rw [observed] at hm
  exact (image u).mpr hm

/-- The full numerical condition fails on the explicit hidden displacement 2. -/
theorem parity_numerical : data.numericalFailure integerStrategy rows {false} ≠ none := by
  intro h
  have he := (data.numericalFailure_none_iff _ _ _).mp h _ hidden_pair.1
  change (1 : Mat ℤ 1 1) *ᵥ (fun _ => 2) = 0 at he
  rw [Matrix.one_mulVec] at he
  exact (by decide : (2 : ℤ) ≠ 0) (congrFun he 0)

/-- Including the integer observation removes the hidden numerical displacement. -/
theorem exact_numerical : data.numericalFailure integerStrategy rows Finset.univ = none := by
  rw [Data.numericalFailure_none_iff]
  intro u hu
  have hm := hu.2 true (Finset.mem_univ _)
  rw [observed] at hm
  have hz : u = 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact zero_dvd_iff.mp hm
  rw [hz, map_zero]

/-- A parity of one and an exact value of zero cannot have a representative. -/
theorem inconsistent :
    data.representative integerStrategy rows Finset.univ (fun j => if j then 0 else 1) = none := by
  rw [Data.representative_none_iff]
  rintro ⟨v, _, hm⟩
  have h₀ := hm true (Finset.mem_univ _)
  have h₁ := hm false (Finset.mem_univ _)
  rw [observed] at h₀ h₁
  change (0 : ℤ) ∣ v 0 - 0 at h₀
  change (2 : ℤ) ∣ v 0 - 1 at h₁
  rw [sub_zero, zero_dvd_iff] at h₀
  rw [h₀] at h₁
  exact (by decide : ¬ (2 : ℤ) ∣ 0 - 1) h₁

/-- With no questions the decision scan gives a direction outside
the image, and the routine returns actual inputs with different answers. -/
theorem no_question_pair :
    ∃ v u, data.decisionWitness integerStrategy rows ∅ = some (v, u) ∧
      data.E.Solvable v ∧ ¬ data.E.Solvable (v + u) := by
  have hsol : data.E.Solvable 0 := by
    refine ⟨0, ?_⟩
    rw [map_zero, rhs, map_zero, add_zero]
    rfl
  obtain ⟨a, ha⟩ := (data.anchor_exists_iff integerStrategy).mpr
    ⟨0, data.origin_mem, hsol⟩
  cases he : data.decisionFailure integerStrategy rows ∅ with
  | none =>
    have hh : data.Hidden rows ∅ (fun _ => 1) :=
      ⟨direction _, fun j hj => (Finset.notMem_empty j hj).elim⟩
    have h := (image _).mp ((data.decisionFailure_none_iff _ _ _).mp he _ hh)
    exact ((by decide : ¬ (2 : ℤ) ∣ 1) h).elim
  | some u =>
    have hw := data.decisionWitness_of_results _ _ _ ha he
    obtain ⟨_, _, _, hx, hy⟩ := data.decisionWitness_some _ _ _ hw
    exact ⟨_, _, hw, hx, hy⟩

end SHIGURE.Correction.Effective.Integer
