import Formal.SHIGURE.Part4.HomologicalFoundations.CountableTower

/-!
# Stable images in the Mittag–Leffler argument (Appendix C.4)

Implementation notes. Intersecting all images gives a canonical submodule
even before stabilization. This avoids choosing a sequence of cutoffs in the
definition of either the submodule or the quotient tower.
-/

noncomputable section

namespace SHIGURE.CountableTower

universe u v
variable {R : Type u} [CommRing R] {M : ℕ → Type v}
  [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  (r : ∀ n, M (n + 1) →ₗ[R] M n)

/-- C.4, elements occurring in the image of every later transition. -/
def stableImage (n : ℕ) : Submodule R (M n) :=
  ⨅ (m : ℕ) (h : n ≤ m), LinearMap.range (transition r n h)

/-- Membership test for the stable image in C.4. -/
theorem mem_stableImage_iff {n : ℕ} (x : M n) :
    x ∈ stableImage r n ↔ ∀ m, ∀ h : n ≤ m, ∃ y, transition r n h y = x := by
  simp only [stableImage, Submodule.mem_iInf, LinearMap.mem_range]

/-- C.4, the eventual image is attained at all sufficiently late stages. -/
theorem stableImage_eq_range (hr : MittagLeffler r) (n : ℕ) :
    ∃ m, ∃ h : n ≤ m, ∀ k, ∀ g : m ≤ k,
      stableImage r n = LinearMap.range (transition r n (h.trans g)) := by
  obtain ⟨m, h, hm⟩ := hr n
  refine ⟨m, h, fun k g => le_antisymm ?_ ?_⟩
  · exact fun x hx => (mem_stableImage_iff r x).mp hx k _
  · rw [hm k g]
    intro x hx
    apply (mem_stableImage_iff r x).mpr
    intro i hi
    rw [← hm (max m i) (le_max_left _ _)] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨transition r i (le_max_right _ _) y,
      DFunLike.congr_fun (transition_comp r hi (le_max_right m i)) y⟩

/-- The image submodules form a subtower, even without the ML hypothesis. -/
theorem map_stableImage (n : ℕ) {x : M (n+1)} (hx : x ∈ stableImage r (n+1)) :
    r n x ∈ stableImage r n := by
  apply (mem_stableImage_iff r _).mpr
  intro m h
  obtain rfl | hm := h.eq_or_lt
  · exact ⟨r n x, by simp⟩
  · obtain ⟨y, rfl⟩ := (mem_stableImage_iff r x).mp hx m hm
    refine ⟨y, ?_⟩
    rw [← transition_comp r (Nat.le_succ n) hm, transition_succ r (le_refl n)]
    simp

/-- The restricted linear maps of C.4. -/
def imageStep (n : ℕ) : stableImage r (n+1) →ₗ[R] stableImage r n :=
  (r n).restrict (fun _ hx => map_stableImage r n hx)

/-- Compatibility of the C.4 restricted map with the inclusion. -/
@[simp] theorem imageStep_val (n : ℕ) (x : stableImage r (n+1)) :
    (imageStep r n x).val = r n x.val := rfl

/-- C.4, a common late stage lifts each element of the stable image. -/
theorem imageStep_surjective (hr : MittagLeffler r) (n : ℕ) :
    Function.Surjective (imageStep r n) := by
  obtain ⟨m, h, hm⟩ := stableImage_eq_range r hr (n+1)
  intro x
  obtain ⟨y, hy⟩ := (mem_stableImage_iff r x.val).mp x.property m (Nat.le_of_succ_le h)
  have ht : transition r (n+1) h y ∈ stableImage r (n+1) := by
    rw [hm m (le_refl _)]
    exact ⟨y, rfl⟩
  refine ⟨⟨_, ht⟩, Subtype.ext ?_⟩
  rw [← transition_comp r (Nat.le_succ n) h, transition_succ r (le_refl n)] at hy
  simpa using hy

/-- The quotient tower of C.4, with the induced linear transition. -/
def quotientStep (n : ℕ) : (M (n+1) ⧸ stableImage r (n+1)) →ₗ[R] (M n ⧸ stableImage r n) :=
  Submodule.mapQ _ _ (r n) (fun _ hx => map_stableImage r n hx)

/-- C.4, composite transition on a quotient representative. -/
theorem quotient_transition (n : ℕ) {m : ℕ} (h : n ≤ m) (x : M m) :
    transition (M := fun i => M i ⧸ stableImage r i) (quotientStep r) n h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (transition r n h x) := by
  induction h with
  | refl => simp
  | @step j h ih =>
    rw [transition_succ _ h, transition_succ r h]
    exact ih (r j x)

/-- C.4, the quotient transitions into a fixed stage are eventually zero. -/
theorem quotient_eventually_zero (hr : MittagLeffler r) (n : ℕ) :
    ∃ m, ∃ h : n ≤ m, ∀ k, ∀ g : m ≤ k,
      transition (M := fun i => M i ⧸ stableImage r i) (quotientStep r) n (h.trans g) = 0 := by
  obtain ⟨m, h, hm⟩ := stableImage_eq_range r hr n
  refine ⟨m, h, fun k g => LinearMap.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (stableImage r k).mkQ_surjective x
  change transition (M := fun i => M i ⧸ stableImage r i) (quotientStep r) n (h.trans g) (Submodule.Quotient.mk y) = 0
  rw [quotient_transition, Submodule.Quotient.mk_eq_zero, hm k g]
  exact ⟨y, rfl⟩

end SHIGURE.CountableTower
