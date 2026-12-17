import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedRelations

/-! # The zero locus of the fixed equations of Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K)
namespace Constants
variable {P K L}
  [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)] (c : P.Constants K L B)

/-- The full equations cut out precisely the valid fixed coefficients.
The inverse determinant equations vanish already in the original ring. -/
theorem vanish_iff :
    (∀ b ∈ c.equations, π b = 0) ↔ (c.map π).Valid := by
  constructor
  · intro h
    constructor
    · rw [linear_iff]
      intro i a j
      rw [← P.linearEntry_map π]
      exact h _ (.inl ⟨i,a,j,rfl⟩)
    · intro i hi
      apply (Chart.read_zero_iff k (P.A (K.tgt i)) _).mp
      intro j
      rw [defect_entry]
      exact h _ (.inr (.inl ⟨i,hi,j,rfl⟩))
    · funext i
      apply (Chart.read_zero_iff k (P.A (K.finish i)) _).mp
      intro j
      rw [script_entry]
      exact h _ (.inr (.inr (.inl ⟨i,j,rfl⟩)))
  · rintro v _ (⟨i,a,j,rfl⟩ | ⟨i,hi,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨e,rfl⟩)
    · rw [linearEntry_map]
      exact (P.linear_iff K R).mp v.aligned i a j
    · rw [← defect_entry,v.law i hi,map_zero,Pi.zero_apply]
    · rw [← script_entry,v.coherent,Pi.zero_apply,map_zero,Pi.zero_apply]
    · rw [Chart.mapped_inverse,sub_self,map_zero]

end Constants
end Core

end SHIGURE.AffineReduction
