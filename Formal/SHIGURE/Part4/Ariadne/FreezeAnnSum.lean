import Formal.SHIGURE.Part4.Ariadne.FreezeAnnData
import Mathlib.LinearAlgebra.Prod

/-! # Splitting a functional that vanishes on an intersection -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {A B C : Type*} (W : Type*)
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup W]
  [Module R A] [Module R B] [Module R C] [Module R W]

/-- A functional on U + V can be chosen to vanish on U and agree
with f on V as soon as f kills U ∩ V. Construct it on the image
of the sum map and extend it to the ambient module. -/
theorem split (U V : Submodule R A)
    (h : ∀ P : Submodule R A, Function.Surjective (pull W P.subtype))
    (f : A →ₗ[R] W) (hf : f ∈ annihilator W (U ⊓ V)) :
    ∃ g ∈ annihilator W U, f - g ∈ annihilator W V := by
  let p := U.subtype.coprod V.subtype
  let b := (f.comp V.subtype).comp (LinearMap.snd R U V)
  have hb : p.ker ≤ b.ker := by
    rintro ⟨x,y⟩ hxy
    change x.val + y.val = 0 at hxy
    change f y.val = 0
    apply (mem_ann W _ f).mp hf
    exact ⟨by rw [eq_neg_of_add_eq_zero_right hxy]; exact U.neg_mem x.property, y.property⟩
  obtain ⟨g,hg⟩ := (show b ∈ (pull W p).range by
    rw [← ann_kernel W p (h _), mem_ann]
    exact hb)
  refine ⟨g,(mem_ann W _ _).mpr ?_,(mem_ann W _ _).mpr ?_⟩
  · intro x hx
    have eq := DFunLike.congr_fun hg (⟨x,hx⟩,0)
    change g (x + 0) = f 0 at eq
    rw [add_zero,map_zero] at eq
    exact eq
  · intro y hy
    have eq := DFunLike.congr_fun hg (0,⟨y,hy⟩)
    change g (0 + y) = f y at eq
    rw [zero_add] at eq
    exact sub_eq_zero.mpr eq.symm

/-- Annihilators exchange intersection and sum for both coefficient systems. -/
theorem ann_inf (U V : Submodule R A)
    (h : ∀ P : Submodule R A, Function.Surjective (pull W P.subtype)) :
    annihilator W (U ⊓ V) = annihilator W U ⊔ annihilator W V := by
  apply le_antisymm
  · intro f hf
    obtain ⟨g,hg,hv⟩ := split W U V h f hf
    exact Submodule.mem_sup.mpr ⟨g,hg,f-g,hv,add_sub_cancel _ _⟩
  · apply sup_le
    · exact fun f hf => (mem_ann W _ f).mpr (inf_le_left.trans ((mem_ann W _ f).mp hf))
    · exact fun f hf => (mem_ann W _ f).mpr (inf_le_right.trans ((mem_ann W _ f).mp hf))

end SHIGURE.Ariadne.Freeze
