import Formal.SHIGURE.Part6.RepairObservation.Strata.Scalar

/-! # Sufficient sets on the one-loop correction scope

## Implementation notes

Apply the selection criterion on attained fibers of the full matrix
system. Zero and one collide either at the exceptional parameter or when
the sole question is omitted. The numerical criterion uses that common
corrections of these two inputs are impossible at every parameter.
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization

open Matrix Regular RepairCharts Query Query.Decision
variable {k F : Type*} [Field k] [Field F] (φ : Base k →+* F)
  (s : Set Unit)

local notation "E" => system φ

/-- Agreement of zero and one for either source of information loss. -/
theorem system_collision (h : φ (parameter k) = 0 ∨ () ∉ s) :
    observe ((E).ask oneRow) s (point φ 0) = observe ((E).ask oneRow) s (point φ 1) := by
  apply observe_eq_iff.mpr
  rintro ⟨⟩ hj
  funext d
  rw [system_reply, system_reply]
  rcases h with ht | hs
  · rw [ht, zero_mul, zero_mul]
  · exact (hs hj).elim

/-- At a nonzero parameter every set suffices to decide. At zero even the
full set fails to distinguish the repairable and impossible inputs. -/
theorem decision_names :
    ((E).profile oneRow).decides s ↔ φ (parameter k) ≠ 0 := by
  change Selects (observe ((E).ask oneRow) s) (E).decision ↔ _
  rw [selects_iff_common]
  constructor
  · intro h ht
    obtain ⟨z, hz⟩ := h (point φ 0)
    have h₀ := (system_decision φ _ _).mp (hz (point φ 0) rfl)
    have h₁ := (system_decision φ _ _).mp (hz (point φ 1) (system_collision φ s (.inl ht)))
    exact one_impossible φ ht (h₁.mp (h₀.mpr ⟨0, fits_zero φ⟩))
  · intro ht _
    refine ⟨true, fun y _ => (system_decision φ y true).mpr ?_⟩
    exact ⟨fun _ => ⟨_, (fits_iff φ _ _).mpr (mul_inv_cancel_left₀ ht (y.val ()))⟩,
      fun _ => rfl⟩

/-- A numerical common answer exists exactly away from zero and with the
unique question included. The upper bound recovers the scalar from its reply. -/
theorem numerical_names :
    ((E).profile oneRow).corrects s ↔ φ (parameter k) ≠ 0 ∧ () ∈ s := by
  change Selects (observe ((E).ask oneRow) s) (E).numerical ↔ _
  rw [selects_iff_common]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h (point φ 0)
    have h₀ := (system_numerical φ _ _).mp (hz (point φ 0) rfl)
    have bad (hc : φ (parameter k) = 0 ∨ () ∉ s) : False :=
      incompatible φ _ h₀ ((system_numerical φ _ _).mp
        (hz (point φ 1) (system_collision φ s hc)))
    exact ⟨fun ht => bad (.inl ht), Classical.byContradiction fun hs => bad (.inr hs)⟩
  · rintro ⟨ht, hs⟩ x
    refine ⟨some (fun _ => (φ (parameter k))⁻¹ * x.val ()), ?_⟩
    intro y h
    have e := congrFun (observe_eq_iff.mp h () hs) ()
    rw [system_reply, system_reply] at e
    apply (system_numerical φ y _).mpr
    exact (fits_iff φ _ _).mpr
      ((mul_inv_cancel_left₀ ht (x.val ())).trans (mul_left_cancel₀ ht e))

/-- The determinantal decision test on the generated matrices. -/
theorem decision_rank_test :
    ((E).bundle oneRow s).ranks.Decides ↔ φ (parameter k) ≠ 0 := by
  letI : Fintype cells.F := inferInstanceAs (Fintype Unit)
  exact ((E).decision_test oneRow s).symm.trans (decision_names φ s)

/-- The numerical test detects both the parameter and the selected name. -/
theorem numerical_rank_test :
    ((E).bundle oneRow s).ranks.Corrects ↔ φ (parameter k) ≠ 0 ∧ () ∈ s :=
  ((E).numerical_test oneRow s).symm.trans (numerical_names φ s)

end SHIGURE.Ariadne.Specialization
