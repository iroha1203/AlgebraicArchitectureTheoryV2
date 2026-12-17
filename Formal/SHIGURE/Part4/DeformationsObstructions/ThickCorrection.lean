import Formal.SHIGURE.Part4.DeformationsObstructions.ThickKernel

/-! # Extracting and realizing differences of lifts -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)
  (A : Type v) [AddCommGroup A] [Module k A]

variable [Module.Free k A]

/-- Every coefficient changes the translation inside a single fiber. -/
theorem reduce_insert (h : A ⊗[k] Kernel π) : reduce π A (insert π A h) = 0 :=
  (exact_iff π A _).mpr ⟨h,rfl⟩

/-- Canonical linear identification with the actual kernel in the vertex module. -/
def kernelIso : A ⊗[k] Kernel π ≃ₗ[k] LinearMap.ker (reduce π A) :=
  LinearEquiv.ofBijective ((insert π A).codRestrict _ (reduce_insert π A))
    ⟨fun _ _ e => faithful π A (congrArg Subtype.val e),by
      rintro ⟨x,hx⟩
      obtain ⟨a,ha⟩ := (exact_iff π A x).mp hx
      exact ⟨a,Subtype.ext ha⟩⟩

/-- Reading the kernel equivalence in the ambient space recovers the inclusion. -/
theorem kernelIso_apply (h : A ⊗[k] Kernel π) : (kernelIso π A h).val = insert π A h := rfl

/-- The vector taking one lift to another is determined by the actual translations. -/
def difference (x y : B ⊗[k] A) (e : reduce π A x = reduce π A y) : A ⊗[k] Kernel π :=
  (kernelIso π A).symm ⟨x-y,by rw [LinearMap.mem_ker,map_sub,e,sub_self]⟩

/-- Subtraction in the ambient module and extraction are inverse on every fiber. -/
theorem insert_difference (x y : B ⊗[k] A) (e : reduce π A x = reduce π A y) :
    insert π A (difference π A x y e) = x - y :=
  congrArg Subtype.val ((kernelIso π A).apply_symm_apply
    ⟨x-y,by rw [LinearMap.mem_ker,map_sub,e,sub_self]⟩)

/-- Classification of translations with the same reduction, including uniqueness. -/
theorem same_iff (x y : B ⊗[k] A) :
    reduce π A x = reduce π A y ↔ ∃! h, x = insert π A h + y := by
  constructor
  · intro e
    have d := insert_difference π A x y e
    exact ⟨_,(eq_sub_iff_add_eq.mp d).symm,fun h hh =>
      faithful π A ((eq_sub_iff_add_eq.mpr hh.symm).trans d.symm)⟩
  · rintro ⟨h,rfl,_⟩
    rw [map_add,reduce_insert,zero_add]

end SHIGURE.AffineReduction
