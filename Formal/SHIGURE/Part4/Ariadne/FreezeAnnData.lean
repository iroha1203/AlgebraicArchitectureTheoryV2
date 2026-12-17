import Formal.SHIGURE.Part4.Ariadne.FreezeExactData

/-! # Annihilators and images for both dualities in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {A B C : Type*} (W : Type*)
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup W]
  [Module R A] [Module R B] [Module R C] [Module R W]

/-- Vanishing on the submodule, computed by the actual restriction. -/
def annihilator (U : Submodule R A) : Submodule R (A →ₗ[R] W) :=
  (pull W U.subtype).ker

/-- Test vanishing on all elements, including when U is zero. -/
theorem mem_ann (U : Submodule R A) (f : A →ₗ[R] W) :
    f ∈ annihilator W U ↔ U ≤ f.ker := by
  change pull W U.subtype f = 0 ↔ _
  rw [pull_zero, Submodule.range_subtype]

/-- Annihilating a sum means annihilating each summand. -/
theorem ann_sup (U V : Submodule R A) :
    annihilator W (U ⊔ V) = annihilator W U ⊓ annihilator W V := by
  ext f
  rw [Submodule.mem_inf, mem_ann, mem_ann, mem_ann, sup_le_iff]

/-- The dual cycles annihilate precisely the image of the differential. -/
theorem ann_image (f : A →ₗ[R] B) :
    annihilator W f.range = (pull W f).ker := by
  ext u
  exact (mem_ann W _ u).trans (pull_zero W f u).symm

/-- A functional killing the kernel descends to the image, where it
can be extended if restriction from the codomain is onto. -/
theorem ann_kernel (f : A →ₗ[R] B)
    (h : Function.Surjective (pull W f.range.subtype)) :
    annihilator W f.ker = (pull W f).range := by
  ext u
  rw [mem_ann]
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := (descends W f.rangeRestrict
      (LinearMap.range_eq_top.mp f.range_rangeRestrict) u).mpr
      (by rw [LinearMap.ker_rangeRestrict]; exact hu)
    obtain ⟨v,rfl⟩ := h w
    exact ⟨v,hw⟩
  · rintro ⟨v,rfl⟩ a ha
    change v (f a) = 0
    rw [show f a = 0 from ha, map_zero]

end SHIGURE.Ariadne.Freeze
