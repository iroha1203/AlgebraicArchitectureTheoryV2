import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFiber

/-! # Extraction of the unique correction of each actual edge -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k B R : Type u} [CommRing k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] (π : B →ₐ[k] R)
  {A : Type v} [AddCommGroup A] [Module k A]
  {C : Type w} [AddCommGroup C] [Module k C] (ρ : A ≃ₗ[k] C)

variable [Module.Free k C] {ρ} {f : Operation ρ R}

/-- Relative to one lift, the full fiber is in bijection with target corrections. -/
theorem move_bijective (g : Fiber π ρ f) : Function.Bijective (move π g) := by
  constructor
  · intro h h' e
    have a := congrArg (fun p : Fiber π ρ f => p.val.val 0) e
    dsimp only at a
    rw [move_zero,move_zero] at a
    exact faithful π C (add_right_cancel a)
  · intro p
    have e := ((reduces_iff π ρ _ _).mp p.property).trans
      ((reduces_iff π ρ _ _).mp g.property).symm
    obtain ⟨h,hh,_⟩ := (same_iff π C _ _).mp e
    exact ⟨h,fiber_ext π _ _ ((move_zero π g h).trans hh.symm)⟩

/-- This parametrizes all maps, before passing to any isomorphism classes. -/
def fiberIso (g : Fiber π ρ f) : C ⊗[k] Kernel π ≃ Fiber π ρ f :=
  Equiv.ofBijective _ (move_bijective π g)

/-- Extraction then reconstruction recovers the original value at every input. -/
theorem extract_apply (g p : Fiber π ρ f) (x : B ⊗[k] A) :
    p.val.val x = insert π C ((fiberIso π g).symm p) + g.val.val x := by
  rw [← move_apply]
  exact congrArg (fun q : Fiber π ρ f => q.val.val x)
    ((fiberIso π g).apply_symm_apply p).symm

end SHIGURE.AffineReduction
