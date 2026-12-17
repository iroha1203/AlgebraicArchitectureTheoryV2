import Formal.SHIGURE.Part4.DeformationsObstructions.ThickData
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-! # The actual affine maps with prescribed linear core in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k : Type u} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]
  {C : Type w} [AddCommGroup C] [Module k C] (ρ : A ≃ₗ[k] C)
  (T : Type u) [CommRing T] [Algebra k T]

/-- All affine maps on the extended modules with exactly the prescribed core. -/
abbrev Operation :=
  {f : (T ⊗[k] A) →ᵃ[T] (T ⊗[k] C) // f.linear = (ρ.baseChange k T A C).toLinearMap}

/-- Add a translation to the given linear equivalence. -/
def realize (a : T ⊗[k] C) : Operation ρ T :=
  ⟨⟨fun x => ρ.baseChange k T A C x + a,(ρ.baseChange k T A C).toLinearMap,
    fun p v => by
      change ρ.baseChange k T A C (v + p) + a = _
      rw [map_add,add_assoc]
      rfl⟩,rfl⟩

/-- Evaluation of an operation constructed from its constant term. -/
theorem realize_apply (a : T ⊗[k] C) (x : T ⊗[k] A) :
    (realize ρ T a).val x = ρ.baseChange k T A C x + a := rfl

/-- Its translation part is exactly the specified one. -/
theorem realize_zero (a : T ⊗[k] C) : (realize ρ T a).val 0 = a := by
  rw [realize_apply,map_zero,zero_add]

/-- The fixed-core condition recovers the whole map from its value at zero. -/
def translation : Operation ρ T ≃ (T ⊗[k] C) where
  toFun f := f.val 0
  invFun := realize ρ T
  left_inv f := Subtype.ext (AffineMap.ext_linear f.property.symm (realize_zero ρ T _))
  right_inv := realize_zero ρ T

/-- Every affine map with this core acts by the translation read at zero. -/
theorem apply_eq (f : Operation ρ T) (x : T ⊗[k] A) :
    f.val x = ρ.baseChange k T A C x + f.val 0 := by
  exact congrArg (fun g : Operation ρ T => g.val x)
    ((translation ρ T).symm_apply_apply f).symm

end SHIGURE.AffineReduction
