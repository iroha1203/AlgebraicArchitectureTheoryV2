import Formal.SHIGURE.Part4.Ariadne.FreezeCharData

/-! # Recovering the prescribed character group from the rational circle -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

variable {m : ℕ} (a : ∀ x : A, m • x = 0)

/-- The value of every rational circle character on A is already killed by m. -/
theorem value_mem (χ : CharacterModule A) (x : A) (h : ∀ y : A, m • y = 0) :
    χ x ∈ fractions m := by
  change m • χ x = 0
  rw [← map_nsmul, h, map_zero]

/-- Restrict the codomain, retaining the underlying additive character. -/
def narrow (χ : CharacterModule A) : Characters m A :=
  AddMonoidHom.codRestrict (show A →+ AddCircle (1 : ℚ) from χ) (fractions m)
    (fun x => value_mem χ x a)

/-- Include the prescribed fractions back into the rational circle. -/
def widen (χ : Characters m A) : CharacterModule A :=
  (fractions m).subtype.comp χ

/-- Character modules and the specified value group yield the same characters. -/
def charactersEquiv : CharacterModule A ≃+ Characters m A where
  toFun := narrow a
  invFun := widen
  left_inv _ := CharacterModule.ext A (fun _ => rfl)
  right_inv _ := AddMonoidHom.ext (fun _ => rfl)
  map_add' _ _ := AddMonoidHom.ext (fun _ => rfl)

end SHIGURE.Ariadne.Freeze
