import Formal.SHIGURE.Part6.ObservationRevision.DifferenceRecords
import Formal.SHIGURE.Part6.ObservationRevision.Endpoints

/-! # The structural dependency in Example 19.13

## Implementation notes

Use the same direct specifications in both calculations of the cone.
Putting the difference into the record for ω would change the seed and
obscure the role of the common rule in (19.2). The incomplete calculation
omits this rule at both ends. Its solutions correspond exactly to a
second presentation with the same records and no arithmetic background.
-/

namespace SHIGURE.Observation.DifferenceRecords
open Revision

/-- The arithmetic test in Example 19.13 reads all three primitive quantities. -/
def link : Constraint (fun _ : Fin 3 => ℤ) := ⟨Set.univ, difference⟩

open Classical in
/-- The coordinates prescribed by a selection in Setting 19.10, with the
structural rules of Setting 19.3 supplied separately. -/
noncomputable def system (R : Set (Constraint (fun _ : Fin 3 => ℤ))) (S : Set (Fin 3)) :
    Endpoint (fun _ : Fin 3 => ℤ) :=
  ⟨R, fun i => if i ∈ S then some 0 else none⟩

/-- The support requirement in Setting 19.3 holds for both choices of
background at every selection, including the two ends of the addition. -/
theorem system_local (S) : (system {link} S).Local ∧ (system ∅ S).Local := by
  refine ⟨?_, fun _ h => h.elim⟩
  rintro c (hc : c = link)
  subst c
  exact dependsOn_univ difference

/-- Endpoint API for Example 19.13. Each selected candidate constrains one entry. -/
theorem mem_system (R S x) : x ∈ (system R S).solutions ↔
    (∀ c ∈ R, c.test x) ∧ ∀ i ∈ S, x i = 0 := by
  classical
  rw [Endpoint.mem_solutions]
  refine and_congr_right' ⟨fun h i hi => h i 0 (if_pos hi), ?_⟩
  intro hx i y hy
  change (if i ∈ S then some (0 : ℤ) else none) = some y at hy
  split at hy
  · exact (hx i ‹i ∈ S›).trans (Option.some.inj hy)
  · contradiction

/-- The coordinate representation of Setting 19.3 is exact for every selection
in Example 19.13. Realize the reverse inclusion with constant quantity tables. -/
theorem image_eq (S) : coord '' (data.select S).Comp = (system {link} S).solutions := by
  ext x
  rw [mem_system]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_iff S w).mp hw
  · exact fun hx => ⟨world x, (mem_iff S _).mpr hx, rfl⟩

/-- Remove the structural condition in Example 19.13 while keeping every entry. -/
def bare : Candidates frame (Fin 3) := { data with trusted := ⟨Set.univ, ∅⟩ }

/-- With the background removed, only the selected graph entries remain. -/
theorem mem_bare_iff (S w) : w ∈ (bare.select S).Comp ↔ ∀ i ∈ S, coord w i = 0 := by
  rw [Candidates.mem_select]
  have he (i) : Entry.Matches w (bare.entry i) ↔ coord w i = 0 :=
    w.model.graph_quantity_iff i .empty (0 : ℤ)
  simp only [he]
  exact and_iff_right ⟨trivial, fun _ h => h.elim⟩

/-- Omitting the rule from the endpoint gives precisely the coordinate
image of the presentations without the difference condition. -/
theorem bare_image_eq (S) : coord '' (bare.select S).Comp = (system ∅ S).solutions := by
  ext x
  rw [mem_system]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun _ h => h.elim, (mem_bare_iff S w).mp hw⟩
  · exact fun hx => ⟨world x, (mem_bare_iff S _).mpr hx.2, rfl⟩

/-- In either background the seed from Setting 19.3 consists exactly of
the newly prescribed coordinates. -/
theorem delta_eq (R S) : (system R ∅).delta (system R S) = S := by
  classical
  ext i
  rw [Endpoint.mem_delta]
  by_cases hi : i ∈ S <;> simp [system, hi]

/-- Equation (19.2) propagates any nonempty selection through the difference.
In particular ω alone and the pair ξ, η both reach all coordinates. -/
theorem region_eq_univ {S} (h : S.Nonempty) :
    (system {link} ∅).region (system {link} S) = Set.univ := by
  obtain ⟨i, hi⟩ := h
  have hd := (system {link} ∅).delta_subset (system {link} S)
  rw [delta_eq] at hd
  have hs := (system {link} ∅).split (system {link} S) (c := link) (Or.inl rfl)
  exact Set.eq_univ_of_univ_subset (hs.resolve_right fun ho => ho (show i ∈ link.support from
    trivial) (hd hi))

/-- With no structural rule, the seed itself is closed under (19.2). -/
theorem bare_region_eq (S) : (system ∅ ∅).region (system ∅ S) = S := by
  apply Set.Subset.antisymm
  · apply Endpoint.region_least
    · exact (delta_eq _ _).subset
    · rintro _ ⟨c, hc | hc, rfl⟩ <;> exact hc.elim
  · have hd := (system ∅ ∅).delta_subset (system ∅ S)
    rwa [delta_eq] at hd

/-- Before the addition the trusted difference allows either answer to
the equality in Example 19.13. -/
theorem initial_unknown : value (data.select ∅).Comp question = some .unknown := by
  have hz : world 0 ∈ (data.select ∅).Comp := (mem_iff _ _).mpr ⟨rfl, fun _ _ => rfl⟩
  let x : Fin 3 → ℤ := fun i => if i = 1 then 0 else 1
  refine (value_unknown ⟨_, hz⟩ _).mpr ⟨⟨_, hz, (question_iff _).mpr rfl⟩,
    world x, (mem_iff _ _).mpr ⟨rfl, fun _ h => h.elim⟩, ?_⟩
  exact fun he => (by decide : (1 : ℤ) ≠ 0) ((question_iff _).mp he)

/-- Example 19.13. The cone computed without the difference misses both
inputs of a formula whose actual value changes. Under the reduced
background the same ω record leaves the formula undecided. -/
theorem lost_dependency :
    (system {link} ∅).region (system {link} {2}) = Set.univ ∧
    ({0, 1} : Set (Fin 3)) ⊆ ((system ∅ ∅).region (system ∅ {2}))ᶜ ∧
    value (data.select ∅).Comp question = some .unknown ∧
    value (data.select {2}).Comp question = some .yes ∧
    value (bare.select {2}).Comp question = some .unknown := by
  refine ⟨region_eq_univ ⟨2, rfl⟩, ?_, initial_unknown, omega_support, ?_⟩
  · rw [bare_region_eq]
    simp
  · have hz : world 0 ∈ (bare.select {2}).Comp := (mem_bare_iff _ _).mpr fun _ _ => rfl
    let x : Fin 3 → ℤ := fun i => if i = 0 then 1 else 0
    refine (value_unknown ⟨_, hz⟩ _).mpr ⟨⟨_, hz, (question_iff _).mpr rfl⟩,
      world x, (mem_bare_iff _ _).mpr ?_, ?_⟩
    · rintro i (rfl : i = 2)
      rfl
    · exact fun he => (by decide : (1 : ℤ) ≠ 0) ((question_iff _).mp he)

end SHIGURE.Observation.DifferenceRecords
