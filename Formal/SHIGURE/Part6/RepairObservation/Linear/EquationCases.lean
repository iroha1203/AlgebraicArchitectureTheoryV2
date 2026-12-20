import Formal.SHIGURE.Part6.RepairObservation.Linear.EquationFibers
import Formal.SHIGURE.Part6.RepairObservation.Linear.SectionFactor
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Constant

/-! # Total outputs and the all-impossible exception

## Implementation notes

Compare the very same constant observation before and after the
enlargement in Section 21.7. Its image is a singleton, but the right
hand side (1,v) takes distinct values in both problems. These examples
also test the need for an inhabitant when extending off an empty image.
-/

namespace SHIGURE.Query

/-- For Theorem 20.4 an empty image suffices for an empty target.
A total decoder on the ambient Boolean type would be impossible. -/
theorem empty_image_no_extension :
    Selects (fun _ : Empty => false) (fun x (y : Empty) => x = y) ∧
      ¬ Nonempty (Bool → Empty) := by
  constructor
  · exact (Decision.selects_iff_common _ _).mpr fun x => x.elim
  · exact fun ⟨f⟩ => (f false).elim

/-- In (21.4) the failure symbol works even when the arbitrary
equation has no candidate and its two right hand sides differ. -/
theorem empty_corrections_total :
    ∃ g : Bool → Option Empty, ∀ x : Bool,
      (g false).elim (x ∉ Set.range (Empty.elim : Empty → Bool))
        (fun h => Empty.elim h = x) := by
  refine (equation_numerical_iff (fun _ : Bool => false) Empty.elim id).mpr ?_
  have no (x : Bool) : x ∉ Set.range (Empty.elim : Empty → Bool) := fun ⟨h, _⟩ => h.elim
  exact fun x y _ => ⟨iff_of_false (no x) (no y), fun h => (no x h).elim⟩

end SHIGURE.Query

namespace SHIGURE.Correction.ScopeExamples
open Query

variable (k : Type*) [Field k]

local notation "E" => fixed (second k) (offset k)
local notation "G" => released (second k) (offset k)

/-- Before enlargement the right hand side varies, yet the section
decoder always returns failure, even on a single observation fiber. -/
theorem constant_failure_varying_rhs :
    (E).rhs 0 ≠ (E).rhs 1 ∧
      ∃! g : Set.range (fun _ : k => false) → Option ↥(⊥ : Submodule k (k × k)),
        ∀ x, g (Set.rangeFactorization (fun _ : k => false) x) =
          sectionOutput (E).D (imageSection (E).D) ((E).rhs x) ∧
          (E).Valid x (g (Set.rangeFactorization (fun _ : k => false) x)) := by
  constructor
  · rw [(offset_rhs k 0).1, (offset_rhs k 1).1]
    exact fun e => zero_ne_one (congrArg Prod.snd e)
  · exact ((E).numerical_iff_section_decoder _ id (fun _ : k => false)
      (rangeRestrict_comp_imageSection _)).mp
      ((E).constant_impossible id _ (offset_impossible k)).2

/-- Section 21.7 after enlargement. The same observation admits a
total true decision and no total numerical correction. -/
theorem decision_only :
    (∃ p : Bool → Prop, ∀ v ∈ (Set.univ : Set k), p false ↔ (G).Solvable v) ∧
      ¬ ∃ g : Bool → Option (k × k), ∀ v ∈ (Set.univ : Set k), (G).Valid v (g false) := by
  have sol := released_solvable (second k) (offset k)
  refine ⟨⟨fun _ => True, fun v _ => iff_of_true trivial (sol v)⟩, fun h => ?_⟩
  have eq := (((G).total_numerical_iff Set.univ (fun _ => false)).mp h
    0 (Set.mem_univ _) 1 (Set.mem_univ _) rfl).2 (sol 0)
  rw [(offset_rhs k 0).2, (offset_rhs k 1).2] at eq
  exact zero_ne_one (congrArg Prod.snd eq)

/-- With fixed scope and right hand side v, even a total truth test
cannot exist on the constant reading. -/
theorem decision_fails :
    let A := fixed (LinearMap.id : k →ₗ[k] k) 0
    ¬ ∃ p : Bool → Prop, ∀ v ∈ (Set.univ : Set k), p false ↔ A.Solvable v := by
  intro A h
  have sel := (A.decision_iff_total Set.univ (fun _ => false)).mpr h
  have same := (A.decision_iff Subtype.val (fun _ : (Set.univ : Set k) => false)).mp sel
  have eq := @same ⟨0, Set.mem_univ _⟩ ⟨1, Set.mem_univ _⟩ rfl
  exact one_ne_zero ((scalar_iff k 1).mp (Eq.mp eq (scalar_origin k)))

end SHIGURE.Correction.ScopeExamples
