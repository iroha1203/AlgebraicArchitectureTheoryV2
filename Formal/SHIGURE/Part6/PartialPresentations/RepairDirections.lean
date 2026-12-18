import Formal.SHIGURE.Part6.PartialPresentations.AffineRestriction
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The image and directions of affine repair fibers (Theorem 18.18)

## Implementation notes

Equation (18.6) uses the image of a kernel and the intersection of two
kernels. Keeping these as submodules allows later computations to supply
generators independently of the chosen base point. Translation is a set
image since a translate need not contain zero. Pairwise differences recover
the full direction submodule whenever the fiber has a point.
-/

namespace SHIGURE.Observation.Repair

open Smith Matrix
universe u
variable {R : Type u} [CommRing R] {m n l : ℕ}
variable (M : Mat R m n) (b : Fin m → R) (L : Mat R l n)

/-- The image formula of (18.6) at any particular solution of the global system. -/
theorem range_restriction_eq {p} (hp : M *ᵥ p = b) :
    Set.range (restriction M b L) =
      (L *ᵥ p + ·) '' ↑((LinearMap.ker M.mulVecLin).map L.mulVecLin) := by
  ext c
  simp only [mem_range_iff, Set.mem_image, SetLike.mem_coe, Submodule.mem_map,
    LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨L *ᵥ (q - p), ⟨q - p, ?_, rfl⟩, ?_⟩
    · rw [mulVec_sub, hq, hp, sub_self]
    · rw [mulVec_sub, add_comm, sub_add_cancel]
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨p + d, by rw [mulVec_add, hp, hd, add_zero], mulVec_add _ _ _⟩

variable (c : Fin l → R)

/-- Given a lift as in Theorem 18.18, test membership in `lifts` by subtracting it. -/
theorem mem_lifts_iff_sub_mem {p} (hp : p ∈ lifts M b L c) (q) :
    q ∈ lifts M b L c ↔
      q - p ∈ LinearMap.ker M.mulVecLin ⊓ LinearMap.ker L.mulVecLin := by
  obtain ⟨hm, hl⟩ := (mem_lifts M b L c p).mp hp
  simp only [mem_lifts, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    mulVec_sub, hm, hl, sub_eq_zero]

/-- Translating the common kernel by any lift gives the entire fiber in (18.6). -/
theorem lifts_eq {p} (hp : p ∈ lifts M b L c) :
    lifts M b L c = (p + ·) '' ↑(LinearMap.ker M.mulVecLin ⊓ LinearMap.ker L.mulVecLin) := by
  ext q
  rw [mem_lifts_iff_sub_mem M b L c hp, Set.mem_image]
  constructor
  · exact fun h => ⟨_, h, eq_sub_iff_add_eq'.mp rfl⟩
  · rintro ⟨d, hd, rfl⟩
    rwa [add_sub_cancel_left]

/-- The direction formula of (18.6) as an equality of sets for every nonempty fiber. -/
theorem image2_sub_lifts_eq (h : (lifts M b L c).Nonempty) :
    Set.image2 (· - ·) (lifts M b L c) (lifts M b L c) =
      ↑(LinearMap.ker M.mulVecLin ⊓ LinearMap.ker L.mulVecLin) := by
  ext d
  constructor
  · rintro ⟨q, hq, p, hp, rfl⟩
    exact (mem_lifts_iff_sub_mem M b L c hp q).mp hq
  · intro hd
    obtain ⟨p, hp⟩ := h
    refine ⟨p + d, ?_, p, hp, add_sub_cancel_left _ _⟩
    rw [lifts_eq M b L c hp]
    exact ⟨d, hd, rfl⟩

end SHIGURE.Observation.Repair
