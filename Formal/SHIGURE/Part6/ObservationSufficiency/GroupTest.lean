import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization
import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Observing membership in a subgroup

The group case of Theorem 20.4. The tested subgroup need not be normal.
The image is computed inside the whole observed group.
-/

namespace SHIGURE.Query

universe u v

/-- Boolean formulation of Theorem 20.4 for an arbitrary predicate.
Set-theoretic tests on the image need no input decision procedure. -/
theorem predicate_iff {U : Type u} {B : Type v} (q : U → B) (p : U → Prop) :
    (∃! g : Set.range q → Bool, ∀ x, p x ↔ g (Set.rangeFactorization q x) = true) ↔
      ∀ x y, q x = q y → (p x ↔ p y) := by
  classical
  have eq (g : Set.range q → Bool) :
      (∀ x, p x ↔ g (Set.rangeFactorization q x) = true) ↔
        (fun x => decide (p x)) = g ∘ Set.rangeFactorization q := by
    constructor
    · intro h
      funext x
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using h x
    · intro h x
      change p x ↔ (g ∘ Set.rangeFactorization q) x = true
      rw [← h]
      exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
  simp_rw [eq]
  exact test_iff q p

variable {G : Type u} {Q : Type v} [Group G] [Group Q]

/-- Theorem 20.4, explicit decision rule. Over a visible element in the
image of the subgroup, division by a lift leaves a kernel element. -/
theorem mem_iff_observed_mem {O : G →* Q} {Γ : Subgroup G}
    (h : O.ker ≤ Γ) (x : G) : x ∈ Γ ↔ O x ∈ Γ.map O := by
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, e⟩
    have hd : x / y ∈ Γ := h ((O.div_mem_ker_iff).mpr e.symm)
    exact (div_mul_cancel x y) ▸ Γ.mul_mem hd hy

/-- Theorem 20.4. The test at the identity forces the full kernel
inclusion, which also suffices at every observation. -/
theorem sufficient_mem_iff (O : G →* Q) (Γ : Subgroup G) :
    Sufficient O (fun x => x ∈ Γ) ↔ O.ker ≤ Γ := by
  constructor
  · intro h x hx
    have e : O x = O 1 := (MonoidHom.mem_ker.mp hx).trans (map_one O).symm
    exact (h e).mpr Γ.one_mem
  · intro h x y e
    exact propext ((mem_iff_observed_mem h x).trans
      (e.symm ▸ (mem_iff_observed_mem h y).symm))

/-- The unique test on the actual image, even if the observation is
not onto the proposed value group. -/
theorem factor_mem_iff (O : G →* Q) (Γ : Subgroup G) :
    (∃! g : Set.range O → Prop, (fun x => x ∈ Γ) = g ∘ Set.rangeFactorization O) ↔
      O.ker ≤ Γ :=
  (factor_iff _ _).trans (sufficient_mem_iff O Γ)

end SHIGURE.Query
