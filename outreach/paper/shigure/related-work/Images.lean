import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Minimal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Repair scopes after elimination (Theorem 4.7 and Proposition 4.8a)

A candidate may have several independent correction coordinates. Its contribution
is a linear map to the common space of right hand sides. Scopes are finite.
-/
namespace ArchSigPaper.Images

section
variable {K E W : Type*} [Field K] [AddCommGroup W] [Module K W]
variable {X : E → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
variable (B : ∀ i, X i →ₗ[K] W)

/-- The image of the allowed corrections in the quotient after elimination. -/
def reachable (M : Finset E) : Submodule K W :=
  ⨆ i ∈ M, LinearMap.range (B i)

theorem mem_iff_correction (o : W) (M : Finset E) :
    o ∈ reachable B M ↔ ∃ h : ∀ i, X i, (∑ i ∈ M, B i (h i)) = o := by
  rw [reachable, Submodule.mem_iSup_finset_iff_exists_sum]
  constructor
  · rintro ⟨v, hv⟩
    have hv' (i : E) : ∃ x, B i x = (v i).val := LinearMap.mem_range.mp (v i).property
    refine ⟨fun i => Classical.choose (hv' i), Eq.trans ?_ hv⟩
    exact Finset.sum_congr rfl fun i _ => Classical.choose_spec (hv' i)
  · rintro ⟨h, hh⟩
    exact ⟨fun i => ⟨B i (h i), LinearMap.mem_range.mpr ⟨h i, rfl⟩⟩, hh⟩

theorem reachable_mono {M N : Finset E} (h : M ≤ N) : reachable B M ≤ reachable B N :=
  iSup_le fun i => iSup_le fun hi =>
    le_iSup_of_le i (le_iSup_of_le (h hi) le_rfl)

theorem reachable_singleton (i : E) : reachable B {i} = LinearMap.range (B i) := by
  simp [reachable]

/-- One permitted candidate must change each linear reading that separates o from zero. -/
theorem mem_iff_transversal (o : W) (M : Finset E) :
    o ∈ reachable B M ↔
      ∀ φ : Module.Dual K W, φ o ≠ 0 → ∃ i ∈ M, ∃ x : X i, φ (B i x) ≠ 0 := by
  constructor
  · intro ho φ hφ
    obtain ⟨h, rfl⟩ := (mem_iff_correction B o M).mp ho
    by_contra hn
    apply hφ
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => by
      by_contra hne
      exact hn ⟨i, hi, h i, hne⟩
  · intro hit
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (reachable B M) o).mp
    intro φ hφ
    by_contra hne
    obtain ⟨i, hi, x, hx⟩ := hit φ hne
    have hle : LinearMap.range (B i) ≤ reachable B M :=
      le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    exact hx ((Submodule.mem_dualAnnihilator φ).mp hφ _ (hle (LinearMap.mem_range.mpr ⟨x, rfl⟩)))

private theorem lift_minimal {o p : W}
    (h : ∀ M, Minimal (fun N => o ∈ reachable B N) M →
        Minimal (fun N => p ∈ reachable B N) M) (M : Finset E)
    (ho : o ∈ reachable B M) : p ∈ reachable B M := by
  obtain ⟨N, hNM, hN⟩ := exists_minimal_le_of_wellFoundedLT
    (fun N => o ∈ reachable B N) M ho
  exact reachable_mono B hNM (h N hN).1

theorem minimal_iff_feasible (o p : W) :
    (∀ M, Minimal (fun N => o ∈ reachable B N) M ↔
      Minimal (fun N => p ∈ reachable B N) M) ↔
    (∀ M, o ∈ reachable B M ↔ p ∈ reachable B M) := by
  constructor
  · intro h M
    exact ⟨lift_minimal B (fun N => (h N).mp) M, lift_minimal B (fun N => (h N).mpr) M⟩
  · intro h
    have he : (fun N => o ∈ reachable B N) = (fun N => p ∈ reachable B N) :=
      funext fun N => propext (h N)
    rw [he]
    exact fun _ => Iff.rfl

variable {Y : E → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

/-- Knowing the answers for every right hand side recovers even the individual images. -/
theorem all_feasible_iff_ranges (D : ∀ i, Y i →ₗ[K] W) :
    (∀ o M, o ∈ reachable B M ↔ o ∈ reachable D M) ↔
    (∀ i, LinearMap.range (B i) = LinearMap.range (D i)) := by
  constructor
  · intro h i
    exact SetLike.ext fun o => by simpa only [reachable_singleton] using h o {i}
  · intro h o M
    simp only [reachable, h]
end

/-- Columns C, G, V, with optional cross-effects a and common gain b. -/
def columns (a b : ℚ) (i : Fin 3) : ℚ →ₗ[ℚ] ℚ × ℚ :=
  (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (if i = 0 then (b,b)
    else if i = 1 then (1,a) else (a,1))

abbrev outputs (a b : ℚ) := reachable (X := fun _ : Fin 3 => ℚ) (columns a b)

theorem diagonal (a : ℚ) (ha : a = 0 ∨ a = 2) (M : Finset (Fin 3)) :
    ((1,1) : ℚ × ℚ) ∈ outputs a 1 M ↔ 0 ∈ M ∨ (1 ∈ M ∧ 2 ∈ M) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  constructor
  · intro ho
    by_cases hc : 0 ∈ M
    · exact Or.inl hc
    right
    constructor
    · by_contra hg
      have hsub : M ≤ ({2} : Finset (Fin 3)) := by
        intro i hi
        fin_cases i
        · exact (hc hi).elim
        · exact (hg hi).elim
        · exact Finset.mem_singleton_self _
      have hm := reachable_mono _ hsub ho
      rw [reachable_singleton, LinearMap.mem_range] at hm
      obtain ⟨v, hv⟩ := hm
      rcases ha with rfl | rfl <;> norm_num [columns, Prod.ext_iff, h20, h21] at hv
      linarith
    · by_contra hv
      have hsub : M ≤ ({1} : Finset (Fin 3)) := by
        intro i hi
        fin_cases i
        · exact (hc hi).elim
        · exact Finset.mem_singleton_self _
        · exact (hv hi).elim
      have hm := reachable_mono _ hsub ho
      rw [reachable_singleton, LinearMap.mem_range] at hm
      obtain ⟨g, hg⟩ := hm
      rcases ha with rfl | rfl <;> norm_num [columns, Prod.ext_iff] at hg
      linarith
  · rintro (hc | ⟨hg, hv⟩)
    · apply reachable_mono _ (show ({0} : Finset (Fin 3)) ≤ M from Finset.singleton_subset_iff.mpr hc)
      rw [reachable_singleton, LinearMap.mem_range]
      exact ⟨1, by norm_num [columns, Prod.ext_iff]⟩
    · have hsub : ({1,2} : Finset (Fin 3)) ≤ M := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hg
        · exact hv
      apply reachable_mono _ hsub
      rw [mem_iff_correction]
      refine ⟨fun _ => 1 / (1+a), ?_⟩
      rw [Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
        Finset.sum_singleton]
      rcases ha with rfl | rfl <;> norm_num [columns, Prod.ext_iff, h20, h21]

/-- Identical scope answers at one target can disagree on the next target. -/
theorem changes_after_rotation :
    (∀ M, (1,1) ∈ outputs 0 1 M ↔ (1,1) ∈ outputs 2 1 M) ∧
    (1,0) ∈ outputs 0 1 {1} ∧ (1,0) ∉ outputs 2 1 {1} := by
  refine ⟨fun M => (diagonal 0 (.inl rfl) M).trans (diagonal 2 (.inr rfl) M).symm, ?_, ?_⟩
  · rw [outputs, reachable_singleton, LinearMap.mem_range]
    exact ⟨1, by norm_num [columns, Prod.ext_iff]⟩
  · rw [outputs, reachable_singleton, LinearMap.mem_range]
    rintro ⟨g, hg⟩
    norm_num [columns, Prod.ext_iff] at hg
    linarith

/-- Equal answers for all targets still do not determine a concrete correction. -/
theorem changes_after_scaling :
    (∀ o M, o ∈ outputs 0 1 M ↔ o ∈ outputs 0 2 M) ∧
    (∀ c, columns 0 1 0 c = (1,1) ↔ c = 1) ∧
    (∀ c, columns 0 2 0 c = (1,1) ↔ c = 1/2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [outputs, outputs, all_feasible_iff_ranges]
    intro i
    by_cases hi : i = 0
    · subst i
      refine SetLike.ext fun w => ?_
      rw [LinearMap.mem_range, LinearMap.mem_range]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨c/2, by norm_num [columns, Prod.ext_iff]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨c*2, by norm_num [columns, Prod.ext_iff]⟩
    · simp [columns, hi]
  · intro c
    simp [columns, Prod.ext_iff]
  · intro c
    norm_num [columns, Prod.ext_iff]
    constructor <;> intro h <;> linarith

#print axioms mem_iff_correction
#print axioms mem_iff_transversal
#print axioms minimal_iff_feasible
#print axioms all_feasible_iff_ranges
#print axioms diagonal
#print axioms changes_after_rotation
#print axioms changes_after_scaling

end ArchSigPaper.Images
