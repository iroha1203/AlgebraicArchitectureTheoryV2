import Formal.SHIGURE.Part4.Ariadne.ParallelRepairLocal
import Formal.SHIGURE.Part4.Ariadne.ParallelRelativeProjection
import Formal.SHIGURE.Part4.Ariadne.OmegaData

/-! # Local first cohomology and the denominator of (11.7) in Example 11.18 -/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open AffineTower

variable (v : Bool → F)
local notation "R" => ops v
local notation "D" => selection R R

/-- First cohomology vanishes when every one-cocycle vanishes.
This criterion applies separately to each region of Example 11.18. -/
private theorem trivial_first (C : CochainComplex Ab.{0} ℕ)
    (h : ∀ x : C.X 1, C.d 1 2 x = 0 → x = 0) : Subsingleton (C.homology 1) := by
  apply subsingleton_of_forall_eq 0
  intro q
  obtain ⟨x, hx, rfl⟩ := class_surjective C 1 q
  exact (Gap.cls_zero_iff C 0 x hx).mpr ⟨0, (map_zero (C.d 0 1).hom).trans (h x hx).symm⟩

/-- The retained face detects the unique unfixed edge of either region. -/
private theorem detected (i : Bool) (a : LocalKernel.C1 fixed (region i) D)
    (h : LocalKernel.d1 fixed (region i) D a = 0) : a = 0 := by
  have hz : ((region i).d1 D a.val) ⟨i,rfl⟩ = 0 :=
    congrFun (congrArg Subtype.val h) ⟨i,rfl⟩
  apply read_injective v i
  have hd := local_d v i a
  rw [hz] at hd
  exact hd.symm

/-- In either single-face region of Example 11.18 the fixed side forces the
common coordinate of every relative one-cocycle to vanish, for every input. -/
theorem region_zero (i : Bool) :
    Subsingleton ((LocalKernel.complex fixed (region i) (diagram v)).homology 1) := by
  apply trivial_first
  intro x hx
  rw [LocalKernel.complex_d fixed (region i) (diagram v) 1] at hx
  exact ULift.ext _ _ (detected v i x.down (congrArg ULift.down hx))

/-- For the two regions of Example 11.18 neither restriction image changes
the overlap class in (11.7), independently of the prescribed translations. -/
theorem changes_zero :
    Omega.changes fixed (region false) (region true) (diagram v) = ⊥ := by
  have image (i : Bool) (f : (LocalKernel.complex fixed (region i) (diagram v)).homology 1 →+
      (LocalKernel.complex fixed overlap (diagram v)).homology 1) : f.range ≤ ⊥ := by
    letI := region_zero v i
    rintro _ ⟨a, rfl⟩
    exact AddSubgroup.mem_bot.mpr ((congrArg f (Subsingleton.elim a 0)).trans (map_zero f))
  unfold Omega.changes
  exact bot_unique (sup_le (image false _) (image true _))

end SHIGURE.Ariadne.ParallelEdges
