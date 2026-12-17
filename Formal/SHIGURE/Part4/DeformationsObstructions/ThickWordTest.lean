import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWord

/-! # Two loop edges distinguish the order of affine composition -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test

/-- Two differently named loops at the same vertex. -/
scoped instance loops : Quiver Unit := ⟨fun _ _ => Bool⟩

/-- One edge has identity core, the other negation. -/
def signs : Core ℤ Unit where
  A _ := ModuleCat.of ℤ ℤ
  ρ e := if e.2.2 then LinearEquiv.neg ℤ else LinearEquiv.refl ℤ ℤ

/-- Translate by one on the first loop and negate on the second. -/
def maps : signs.Family ℤ := fun e =>
  realize _ _ (if e.2.2 then 0 else (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))

/-- The actual input word, starting with translation. -/
def forward : Path () () :=
  (Path.cons (Path.nil : Path () ()) (false : Bool) : Path () ()).cons (true : Bool)

/-- Interchange the two loop names. -/
def backward : Path () () :=
  (Path.cons (Path.nil : Path () ()) (true : Bool) : Path () ()).cons (false : Bool)

/-- The suffix negates the preceding translation. -/
theorem propagated : signs.word ℤ maps forward 0 = (1 : ℤ) ⊗ₜ[ℤ] (-1 : ℤ) := by
  change (LinearEquiv.neg ℤ (M := ℤ)).baseChange ℤ ℤ ℤ ℤ
    ((LinearEquiv.refl ℤ ℤ).baseChange ℤ ℤ ℤ ℤ 0 + (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) + 0 = _
  rw [map_zero,zero_add,add_zero,LinearEquiv.baseChange_tmul]
  rfl

/-- Reversing the order does not give the same operation. -/
theorem distinct : signs.word ℤ maps forward ≠ signs.word ℤ maps backward := by
  intro h
  have e := propagated
  rw [h] at e
  change (LinearEquiv.refl ℤ ℤ).baseChange ℤ ℤ ℤ ℤ
    ((LinearEquiv.neg ℤ (M := ℤ)).baseChange ℤ ℤ ℤ ℤ 0 + 0) +
      (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ) = _ at e
  rw [map_zero,zero_add,map_zero,zero_add] at e
  have t := congrArg (TensorProduct.lid ℤ ℤ) e
  rw [lid_tmul,lid_tmul,one_smul,one_smul] at t
  exact (by decide : (1 : ℤ) ≠ -1) t

end Test

end SHIGURE.AffineReduction
