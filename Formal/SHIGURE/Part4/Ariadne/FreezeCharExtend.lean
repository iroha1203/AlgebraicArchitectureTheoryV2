import Formal.SHIGURE.Part4.Ariadne.FreezeCharRead

/-! # Extension and separation of finite coefficient characters -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

variable {m : ℕ}

/-- Extend a character along any injection into a group killed by m.
The extension theorem for ℚ/ℤ gives a character whose values already
belong to the subgroup of fractions in Theorem 11.23. -/
theorem extend (f : A →+ B) (hf : Function.Injective f) (b : ∀ y : B, m • y = 0)
    (χ : Characters m A) : ∃ ψ : Characters m B, ψ.comp f = χ := by
  obtain ⟨ψ,hψ⟩ := CharacterModule.dual_surjective_of_injective f.toIntLinearMap hf (widen χ)
  refine ⟨narrow b ψ, AddMonoidHom.ext fun x => Subtype.ext ?_⟩
  exact DFunLike.congr_fun hψ x

/-- The characters with exactly this prescribed value group separate
every nonzero element, including in the finite case of Theorem 11.23. -/
theorem separate (a : ∀ y : A, m • y = 0) {x : A} (hx : x ≠ 0) :
    ∃ χ : Characters m A, χ x ≠ 0 := by
  obtain ⟨ψ,hψ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
  exact ⟨narrow a ψ, fun h => hψ (congrArg Subtype.val h)⟩

end SHIGURE.Ariadne.Freeze
