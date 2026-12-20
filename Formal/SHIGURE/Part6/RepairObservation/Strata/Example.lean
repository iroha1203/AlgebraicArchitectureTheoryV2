import Formal.SHIGURE.Part6.RepairObservation.Strata.Joint
import Formal.SHIGURE.Part6.RepairObservation.Strata.OneQuery

/-! # Theorem 21.12 recovers both values of Example 21.14

## Implementation notes

Compute the two adaptive optima through the general profile and its static
minimum formula. Then identify these values with the earlier costs for the
scalar predicate on actual repairs. Finally the generic and exceptional
points cannot belong to the same rank part.
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization

open Matrix Regular RepairCharts Query Query.Decision
variable {k F : Type*} [Field k] [Field F] (φ : Base k →+* F)

local notation "E" => system φ

/-- At the exceptional parameter the entire menu fails for both tasks. -/
theorem exceptional_system (h : φ (parameter k) = 0) :
    (E).costs oneRow = (⊤, ⊤) :=
  Prod.ext (((E).decision_infinite oneRow).mpr
      ⟨system_feasible φ, fun ha => (decision_names φ Set.univ).mp ha h⟩)
    (((E).numerical_infinite oneRow).mpr
      ⟨system_feasible φ, fun ha => ((numerical_names φ Set.univ).mp ha).1 h⟩)

/-- Away from zero the empty set is decision sufficient and the only
sufficient numerical set is the singleton. -/
theorem ordinary_system (h : φ (parameter k) ≠ 0) :
    (E).costs oneRow = (0, 1) := by
  rw [(E).costs_minimum]
  apply Prod.ext
  · exact bot_unique (minCount_le
      (P := fun s : Finset Unit => ((E).profile oneRow).decides s)
      (s := ∅) ((decision_names φ _).mpr h))
  · change minCount (fun s : Finset Unit => ((E).profile oneRow).corrects s) = 1
    apply le_antisymm
    · simpa using minCount_le
        (P := fun s : Finset Unit => ((E).profile oneRow).corrects s)
        (s := {()}) ((numerical_names φ _).mpr ⟨h, by simp⟩)
    · apply le_minCount
      intro s hs
      exact_mod_cast Finset.card_pos.mpr
        (show s.Nonempty from ⟨(), ((numerical_names φ s).mp hs).2⟩)

variable (k : Type*) [Field k] (p : PrimeSpectrum (Base k))

/-- The profile of the generated operation family has precisely the earlier
two costs of Example 21.14 at every residue point. -/
theorem profile_costs :
    ((family k).profileAt layout oneRow p Set.univ).costs = costs k p := by
  rw [Data.profileAt_eq]
  let ψ := algebraMap (Base k) p.asIdeal.ResidueField
  change (system ψ).costs oneRow = _
  by_cases ht : scalar k p = 0
  · exact (exceptional_system ψ ht).trans (exceptional k p ht).symm
  · exact (ordinary_system ψ ht).trans (ordinary k p ht).symm

/-- The two profiles on the generic and exceptional points record the
same soluble state and the distinct optimal pairs in the theorem. -/
theorem profile_jump :
    let A := (family k).profileAt layout oneRow (generic k) Set.univ
    let B := (family k).profileAt layout oneRow (origin k) Set.univ
    A.state = .soluble ∧ B.state = .soluble ∧ A.costs = (0, 1) ∧ B.costs = (⊤, ⊤) := by
  have hs (x : PrimeSpectrum (Base k)) :
      ((family k).profileAt layout oneRow x Set.univ).state = .soluble := by
    rw [Data.profileAt_eq]
    let ψ := algebraMap (Base k) x.asIdeal.ResidueField
    exact (system ψ).soluble_iff.mpr (system_feasible ψ)
  exact ⟨hs _, hs _, (profile_costs k _).trans (specialization k).1,
    (profile_costs k _).trans (specialization k).2⟩

/-- The same named question is sufficient at the generic point and
insufficient at the origin. Even generically the numerical test fails
when the question is omitted. -/
theorem rank_pair :
    let A := system (algebraMap (Base k) (generic k).asIdeal.ResidueField)
    let B := system (algebraMap (Base k) (origin k).asIdeal.ResidueField)
    (A.bundle oneRow Set.univ).ranks.Decides ∧ ¬ (B.bundle oneRow Set.univ).ranks.Decides ∧
    (A.bundle oneRow Set.univ).ranks.Corrects ∧ ¬ (B.bundle oneRow Set.univ).ranks.Corrects ∧
    ¬ (A.bundle oneRow ∅).ranks.Corrects := by
  let a := algebraMap (Base k) (generic k).asIdeal.ResidueField
  let b := algebraMap (Base k) (origin k).asIdeal.ResidueField
  exact ⟨(decision_rank_test a _).mpr (generic_nonzero k),
    fun h => (decision_rank_test b _).mp h (origin_zero k),
    (numerical_rank_test a _).mpr ⟨generic_nonzero k, trivial⟩,
    fun h => ((numerical_rank_test b _).mp h).1 (origin_zero k),
    fun h => ((numerical_rank_test a _).mp h).2⟩

/-- Already the decision rank test separates these points, regardless
of which set of questions is considered. -/
theorem ranks_jump (s : Set Unit) :
    let T := ((family k).equations layout Set.univ).bundle oneRow s
    (T.atPoint (generic k)).ranks ≠ (T.atPoint (origin k)).ranks := by
  intro T e
  have h : (T.atPoint (generic k)).ranks.Decides :=
    (decision_rank_test (algebraMap (Base k) (generic k).asIdeal.ResidueField) s).mpr
      (generic_nonzero k)
  rw [e] at h
  exact (decision_rank_test (algebraMap (Base k) (origin k).asIdeal.ResidueField) s).mp h
    (origin_zero k)

end SHIGURE.Ariadne.Specialization
