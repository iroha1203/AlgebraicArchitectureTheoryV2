import Formal.SHIGURE.Part4.Ariadne.FreezeExactData
import Formal.SHIGURE.Part4.Ariadne.FreezeCharExtend

/-! # Dual exactness for finite coefficient characters in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
variable {R : Type*} [CommRing R] {A B C : Type*} (W : Type*)
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup W]
  [Module R A] [Module R B] [Module R C] [Module R W]

/-- Restrict a character along an additive map. -/
def restrictChar (m : ℕ) (f : A →+ B) : Characters m B →+ Characters m A :=
  AddMonoidHom.mk' (fun χ => χ.comp f) fun _ _ => rfl

/-- The integer-linear form of the extension theorem. -/
theorem integer_extend {m : ℕ} (b : ∀ y : B, m • y = 0)
    (f : A →ₗ[ℤ] B) (hf : Function.Injective f) :
    Function.Surjective (pull (fractions m) f) := by
  intro u
  obtain ⟨v,hv⟩ := extend f.toAddMonoidHom hf b u.toAddMonoidHom
  exact ⟨v.toIntLinearMap, LinearMap.ext fun x => DFunLike.congr_fun hv x⟩

/-- Exactness with the original additive character groups. It suffices
that the middle group is killed by m. -/
theorem character_exact {m : ℕ} (b : ∀ y : B, m • y = 0)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f)
    (h : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (restrictChar m g) ∧
      Function.Exact (restrictChar m g) (restrictChar m f) ∧
      Function.Surjective (restrictChar m f) := by
  refine ⟨?_,?_, fun χ => extend f hf b χ⟩
  · intro u v e
    apply AddMonoidHom.ext
    intro c
    obtain ⟨y,rfl⟩ := hg c
    exact DFunLike.congr_fun e y
  · intro u
    have t := pull_exact (fractions m) f.toIntLinearMap g.toIntLinearMap h hg u.toIntLinearMap
    constructor
    · intro e
      obtain ⟨v,hv⟩ := t.mp (LinearMap.ext fun x => DFunLike.congr_fun e x)
      exact ⟨v.toAddMonoidHom, AddMonoidHom.ext fun x => DFunLike.congr_fun hv x⟩
    · rintro ⟨v,rfl⟩
      exact AddMonoidHom.ext fun x => DFunLike.congr_fun (t.mpr ⟨v.toIntLinearMap,rfl⟩) x

end SHIGURE.Ariadne.Freeze
