import Formal.SHIGURE.Part4.Ariadne.NetworkDualFamily
import Formal.SHIGURE.Part4.Ariadne.NetworkDualStraight
import Formal.SHIGURE.Part4.Ariadne.TransversalMinimal

/-! # Minimal scopes in the two systems of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R
local notation "σ" => scalar R R

open Transversal

/-- Exactly the singletons are minimal among nonempty permission sets. -/
theorem minimal_nonempty (S : Set design.Candidate) :
    Minimal (fun U : Set design.Candidate => U.Nonempty) S ↔ S = {b} ∨ S = {c} := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := h.1
    have e := Set.singleton_subset_iff.mpr hd
    have eq := Set.Subset.antisymm (h.2 (Set.singleton_nonempty d) e) e
    rcases candidates d with rfl | rfl
    · exact .inl eq
    · exact .inr eq
  · have one (d : design.Candidate) :
        Minimal (fun U : Set design.Candidate => U.Nonempty) {d} := by
      refine ⟨Set.singleton_nonempty _, ?_⟩
      rintro U ⟨j,hj⟩ hU
      have he : j = d := hU hj
      exact Set.singleton_subset_iff.mpr (he ▸ hj)
    rintro (rfl|rfl)
    · exact one b
    · exact one c

/-- At a nonzero difference exactly the two singletons are minimal. -/
theorem minimal_off (h : y - x ≠ 0) (S : Set design.Candidate) :
    Minimal (fun U => Nonempty (Repairs true x y U)) S ↔ S = {b} ∨ S = {c} := by
  rw [minimal_iff F design T σ (law true x y) finite_cells, full_family x y h]
  simpa only [transversals, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq,
    Set.inter_univ] using minimal_nonempty S

/-- On the diagonal no permissions are needed. -/
theorem minimal_on (h : y - x = 0) (S : Set design.Candidate) :
    Minimal (fun U => Nonempty (Repairs true x y U)) S ↔ S = ∅ :=
  minimal_zero F design T σ (law true x y) finite_cells ((demand_zero x y).mpr h) S

/-- The changed block makes the empty scope minimal at every input. -/
theorem minimal_changed (S : Set design.Candidate) :
    Minimal (fun U => Nonempty (Repairs false x y U)) S ↔ S = ∅ := by
  let Q := ops false x y
  letI := changed_zero x y
  exact minimal_zero F design (selection Q Q) (scalar Q Q) (law false x y)
    finite_cells (Subsingleton.elim _ _) S

end SHIGURE.Ariadne.Network
