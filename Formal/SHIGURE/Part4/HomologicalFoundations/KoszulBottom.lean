import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulCone
import Mathlib.Data.List.Induction
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# The degree-zero quotient of the Koszul complex (Lemma C.3)

Implementation notes. Reverse induction follows the last-element cone of C.3.
Computing the image in the fixed module `M` lets us take one quotient by
`Ideal.ofList rs • ⊤` and avoids comparing a tower of successive quotients.
Regularity only enters the calculation in positive degrees.
-/

namespace SHIGURE.Koszul

open scoped Pointwise

universe u
variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- In the cone step of C.3, the shifted copy of the bottom term contributes
the multiples of the new scalar to the image of the first differential. -/
private theorem cone_bottom_range {M : ModuleCat.{u} R} (K : Chain M) (r : R) :
    LinearMap.range ((K.cone r).bottom.toLinearMap.comp ((K.cone r).d 0)) =
      LinearMap.range (K.bottom.toLinearMap.comp (K.d 0)) ⊔ r • (⊤ : Submodule R M) := by
  ext m
  rw [LinearMap.mem_range, Submodule.mem_sup]
  change (∃ p : K.X 1 × K.X 0, K.bottom (K.coneD r 0 p) = m) ↔ _
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    rw [K.coneD_zero, map_add, map_smul]
    exact ⟨K.bottom (K.d 0 x), ⟨x, rfl⟩, r • K.bottom y,
      Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp ha
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
    refine ⟨(x, K.bottom.symm y), ?_⟩
    change K.bottom (K.coneD r 0 (x, K.bottom.symm y)) = K.bottom (K.d 0 x) + r • y
    rw [K.coneD_zero, map_add, map_smul, K.bottom.apply_symm_apply]

/-- Image computation for `koszul` in Lemma C.3, valid for every sequence,
including the empty list and sequences of zero divisors. -/
theorem bottom_range (rs : List R) :
    LinearMap.range ((koszul M rs).bottom.toLinearMap.comp ((koszul M rs).d 0)) =
      (Ideal.ofList rs • ⊤ : Submodule R M) := by
  induction rs using List.reverseRecOn with
  | nil =>
    change LinearMap.range (0 : (koszul M []).X 1 →ₗ[R] M) = _
    rw [LinearMap.range_zero, Ideal.ofList_nil, Submodule.bot_smul]
  | append_singleton rs r ih =>
    rw [koszul_append, cone_bottom_range, ih, Ideal.ofList_append, Ideal.ofList_singleton,
      Submodule.sup_smul, Submodule.ideal_span_singleton_smul]

/-- The augmentation in C.3 is exact at the bottom term. Pulling back along
`bottom` expresses the quotient map on the actual chain module. -/
theorem bottom_exact (rs : List R) :
    Function.Exact ((koszul M rs).d 0)
      (((Ideal.ofList rs • ⊤ : Submodule R M).mkQ).comp (koszul M rs).bottom.toLinearMap) := by
  rw [LinearMap.exact_iff, LinearMap.ker_comp, Submodule.ker_mkQ, ← bottom_range M rs,
    LinearMap.range_comp]
  exact Submodule.comap_map_eq_of_injective (koszul M rs).bottom.injective _

end SHIGURE.Koszul
