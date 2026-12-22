import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange

/-! # Detecting submodule membership on principal charts

## Implementation notes

For Part 7, Theorem 22.2a(3), the classes with a representative of bounded
degree form a submodule of the quotient algebra. Testing membership in this
submodule lets the charts use different polynomial representatives. The
inverse chart equivalence transports each local span to the localization
of the submodule, so the representatives need no compatibility on overlaps.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open scoped TensorProduct

/-- A local criterion for the bounded representative condition in Theorem 22.2a(3).
The principal opens cover by `hs`, and `e` identifies each chart map with the
unit tensor under `t`. The span condition `h` suffices for any submodule `U`. -/
theorem mem_of_chart_span {R : Type u} [CommRing R] (s : Finset R)
    (hs : Ideal.span (s : Set R) = ⊤) {M : Type u} [AddCommGroup M] [Module R M]
    (U : Submodule R M) (x : M) (Y : s → Type u)
    [∀ i, AddCommGroup (Y i)] [∀ i : s, Module (Localization.Away i.val) (Y i)]
    (t : ∀ i : s, Localization.Away i.val ⊗[R] M ≃ₗ[Localization.Away i.val] Y i)
    (f : ∀ i : s, M → Y i) (e : ∀ (i : s) (y : M), t i (1 ⊗ₜ[R] y) = f i y)
    (h : ∀ i : s, f i x ∈ Submodule.span (Localization.Away i.val) (f i '' (U : Set M))) :
    x ∈ U := by
  apply Submodule.mem_of_isLocalized_span (s : Set R) hs
    (fun i => Localization.Away i.val ⊗[R] M)
    (fun i => TensorProduct.mk R (Localization.Away i.val) M 1)
  intro i
  have unit : (t i).symm.toLinearMap ∘ f i =
      ⇑(TensorProduct.mk R (Localization.Away i.val) M 1) :=
    funext fun y => (t i).symm_apply_eq.mpr (e i y).symm
  rw [← Submodule.restrictScalars_localized' (Localization.Away i.val),
    Submodule.restrictScalars_mem, Submodule.localized'_eq_span,
    ← unit, Set.image_comp, ← Submodule.map_span]
  exact Submodule.mem_map_of_mem (h i)

end SHIGURE.Reconstruction.ProjectiveEquation
