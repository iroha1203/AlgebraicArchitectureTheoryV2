import Formal.SHIGURE.Part6.PartialPresentations.LiftDecision
import Formal.SHIGURE.Part6.PartialPresentations.KernelInclusion
import Formal.SHIGURE.Part6.PartialPresentations.RepairDirections

/-! # Computing the two affine sets in (18.6)

## Implementation notes

The first elimination supplies a particular solution and the difference
basis of global repairs. Restricting the columns gives generators of the
image directions, possibly with redundancy. Elimination on the combined
matrix supplies independent directions of any nonempty fiber. The image
singleton test is separate from the uniqueness test at a specified point.
-/

namespace SHIGURE.Observation.Repair

open Matrix Smith
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [DecidableEq R] {m n l : ℕ}
variable (M : Mat R m n) (b : Fin m → R) (L : Mat R l n) (D : Strategy R)

/-- A computed base point of the restriction image. -/
def imagePoint : Option (Fin l → R) := ((D.reduce M).solve b).map (L *ᵥ ·)

/-- The image is empty precisely on failure of the first elimination. -/
theorem imagePoint_none_iff :
    imagePoint M b L D = none ↔ Set.range (restriction M b L) = ∅ := by
  rw [imagePoint, Option.map_eq_none_iff, Form.solve_none_iff]
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨p, hp, _⟩ := (mem_range_iff M b L c).mp hc
    exact h ⟨p, hp⟩
  · rintro h ⟨p, hp⟩
    exact Set.notMem_empty _ (h ▸ Set.mem_range_self (f := restriction M b L) ⟨p, hp⟩)

/-- Effective image formula in (18.6). The returned point and the columns
of the restricted kernel matrix present the entire image. -/
theorem imagePoint_some {z} (h : imagePoint M b L D = some z) (c) :
    c ∈ Set.range (restriction M b L) ↔
      ∃ t, c = z + (L * (D.reduce M).kernelMatrix) *ᵥ t := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hs := (D.reduce M).solve_some b hp
  rw [mem_range_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, rfl⟩ := ((D.reduce M).affine_iff b hs q).mp hq
    exact ⟨t, by rw [mulVec_add, mulVec_mulVec]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ((D.reduce M).affine_iff b hs _).mpr ⟨t, rfl⟩,
      by rw [mulVec_add, mulVec_mulVec]⟩

/-- A solution returned by the lifting test and the computed free columns
of the combined system give all lifts, with no repetitions. -/
theorem lift_parameters (c) {p} (h : findLift M b L c D = some p) (q) :
    q ∈ lifts M b L c ↔ ∃! t, q = p + (D.reduce (stacked M L)).kernelMatrix *ᵥ t := by
  have hp := (stacked_iff M b L c p).mpr (findLift_some M b L c D h)
  rw [← stacked_iff, (D.reduce _).affine_iff _ hp]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl, fun s hs => (D.reduce _).kernelMatrix_injective (add_left_cancel hs.symm)⟩
  · exact ExistsUnique.exists

/-- Compute the common kernel in (18.6) even if no lift exists. -/
theorem common_kernel_iff (d) :
    d ∈ LinearMap.ker M.mulVecLin ⊓ LinearMap.ker L.mulVecLin ↔
      ∃ t, (D.reduce (stacked M L)).kernelMatrix *ᵥ t = d := by
  have hz : Fin.append (0 : Fin m → R) (0 : Fin l → R) = 0 := by
    funext i
    cases i using Fin.addCases <;> simp
  rw [← Form.kernelMatrix_iff, ← hz, stacked_iff, mem_lifts]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

omit [IsDomain R] [DecidableEq R] in
/-- Exactly one image point means feasibility and invisibility of all
global directions to the restriction. -/
theorem singleton_image_iff :
    (∃ c, Set.range (restriction M b L) = {c}) ↔
      (∃ p, M *ᵥ p = b) ∧ ∀ d, M *ᵥ d = 0 → L *ᵥ d = 0 := by
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨p, hp, he⟩ := (mem_range_iff M b L c).mp (h.symm ▸ Set.mem_singleton c)
    refine ⟨⟨p, hp⟩, fun d hd => ?_⟩
    have hh := (mem_range_iff M b L _).mpr
      ⟨p + d, by rw [mulVec_add, hp, hd, add_zero], rfl⟩
    rwa [h, Set.mem_singleton_iff, mulVec_add, he, add_eq_left] at hh
  · rintro ⟨⟨p, hp⟩, h⟩
    refine ⟨L *ᵥ p, Set.ext fun c => ?_⟩
    rw [mem_range_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [mulVec_sub, sub_eq_zero] using h (q - p) (by rw [mulVec_sub, hq, hp, sub_self])
    · rintro rfl
      exact ⟨_, hp, rfl⟩

/-- Apply two finite matrix tests to decide the first singleton condition. -/
def decideImageSingleton : Decidable (∃ c, Set.range (restriction M b L) = {c}) :=
  letI := (D.reduce M).decideImage b
  letI := decideKernelInclusion D M L
  decidable_of_iff _ (singleton_image_iff M b L).symm

end SHIGURE.Observation.Repair
