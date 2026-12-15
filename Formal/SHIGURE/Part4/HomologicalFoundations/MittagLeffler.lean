import Formal.SHIGURE.Part4.HomologicalFoundations.TowerImages
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerFiniteSum

/-!
# Vanishing of the first derived limit for Mittag–Leffler towers (Appendix C.4)

First solve the equation on the quotient. The defect of any lift is valued
in the stable images, so recursive lifting there gives the final correction.
-/

noncomputable section

namespace SHIGURE.CountableTower

universe u v
variable {R : Type u} [CommRing R] {M : ℕ → Type v}
  [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  (r : ∀ n, M (n + 1) →ₗ[R] M n)

/-- C.4, lift a solution on the quotient, retaining its error in the image tower. -/
theorem exists_approximation (hr : MittagLeffler r) (z : ∀ n, M n) :
    ∃ x : ∀ n, M n, ∀ n, z n - shiftDifference r x n ∈ stableImage r n := by
  obtain ⟨q, hq⟩ := shift_surjective_of_eventually_zero
    (M := fun i => M i ⧸ stableImage r i) (quotientStep r) (quotient_eventually_zero r hr)
    (fun i => (stableImage r i).mkQ (z i))
  choose x hx using fun n => (stableImage r n).mkQ_surjective (q n)
  refine ⟨x, fun n => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change (stableImage r n).mkQ (z n - shiftDifference r x n) = 0
  have he := congrFun hq n
  rw [shiftDifference_apply, ← hx, ← hx] at he
  rw [map_sub, sub_eq_zero]
  exact he.symm

/-- C.4, the shift is surjective after correction in the stable images. -/
theorem shift_surjective_of_mittagLeffler (hr : MittagLeffler r) :
    Function.Surjective (shiftDifference r) := by
  intro z
  obtain ⟨x, hx⟩ := exists_approximation r hr z
  obtain ⟨y, hy⟩ := shift_surjective (M := fun i => stableImage r i) (imageStep r)
    (imageStep_surjective r hr) (fun n => ⟨_, hx n⟩)
  refine ⟨x + (fun n => (y n).val), ?_⟩
  rw [map_add]
  funext n
  rw [Pi.add_apply, ← eq_sub_iff_add_eq']
  exact congrArg Subtype.val (congrFun hy n)

/-- C.4, the term on the left of (13.2) vanishes for a Mittag–Leffler tower. -/
theorem limOne_subsingleton (hr : MittagLeffler r) : Subsingleton (LimOne r) :=
  (limOne_vanishes_iff r).mpr (shift_surjective_of_mittagLeffler r hr)

/-- C.4, surjective transitions already give the entire image at every stage. -/
theorem mittagLeffler_of_surjective (hr : ∀ n, Function.Surjective (r n)) :
    MittagLeffler r := by
  intro n
  refine ⟨n, le_rfl, fun k h => ?_⟩
  have hs : Function.Surjective (transition r n h) := by
    induction h with
    | refl => simp [Function.surjective_id]
    | @step k hk ih =>
      rw [transition_succ r hk]
      exact ih.comp (hr k)
  rw [LinearMap.range_eq_top.mpr hs, transition_self, LinearMap.range_id]

end SHIGURE.CountableTower
