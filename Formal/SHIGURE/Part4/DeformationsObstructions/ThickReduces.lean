import Formal.SHIGURE.Part4.DeformationsObstructions.ThickOperation
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickKernel

/-! # Reduction on all inputs of the affine operation -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)
  {A : Type v} [AddCommGroup A] [Module k A]
  {C : Type w} [AddCommGroup C] [Module k C] (ρ : A ≃ₗ[k] C)

/-- Commutation with reduction on the entire extended module. -/
def Reduces (g : Operation ρ B) (f : Operation ρ R) : Prop :=
  ∀ x, reduce π C (g.val x) = f.val (reduce π A x)

/-- Checking the translation part suffices because the linear cores already agree. -/
theorem reduces_iff (g : Operation ρ B) (f : Operation ρ R) :
    Reduces π ρ g f ↔ reduce π C (g.val 0) = f.val 0 := by
  constructor
  · intro h
    simpa only [map_zero] using h 0
  · intro h x
    rw [apply_eq ρ B g x,map_add,reduce_core,h,apply_eq ρ R f (reduce π A x)]

/-- Lifting the constant term gives an actual lift, with no face relations imposed. -/
theorem exists_operation (hp : Function.Surjective π) (f : Operation ρ R) :
    ∃ g, Reduces π ρ g f := by
  obtain ⟨a,ha⟩ := onto π C hp (f.val 0)
  exact ⟨realize ρ B a,(reduces_iff π ρ _ f).mpr (by rw [realize_zero,ha])⟩

end SHIGURE.AffineReduction
