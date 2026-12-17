import Formal.SHIGURE.Part4.Ariadne.CompareAllLift

/-! # Essential surjectivity for every closed defect in Theorem 11.22 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open HomologicalComplex
variable (F : C ⟶ D) (h₀ : IsIso (homologyMap F 0))
  (h₁ : IsIso (homologyMap F 1)) (h₂ : Mono (homologyMap F 2))

include h₂ in
/-- A target repair witnesses vanishing of the image of the negative
defect. Injectivity in degree two supplies the first source repair. -/
theorem initial (e : C.d 2 3 δ = 0) (k : Object D (F.f 2 δ)) : Nonempty (Object C δ) := by
  let z : Cocycles C 2 := ⟨-δ, by
    change C.d 2 3 (-δ) = 0
    rw [map_neg, e, neg_zero]⟩
  have hz : D.d 1 2 k.value = F.f 2 z.val := by
    change _ = F.f 2 (-δ)
    rw [map_neg, k.law]
  obtain ⟨a,ha⟩ := (injective_iff F 1).mp
    ((AddCommGrpCat.mono_iff_injective _).mp h₂) z ⟨k.value,hz⟩
  exact ⟨⟨a,ha⟩⟩

include h₁ h₂ in
/-- Correct a first lift by a cocycle whose image has the required
difference class from the specified target. -/
theorem essential (e : C.d 2 3 δ = 0) (k : Object D (F.f 2 δ)) :
    ∃ a : Object C δ, Nonempty ((compare F δ).obj a ≅ k) := by
  obtain ⟨a⟩ := initial F h₂ e k
  let w : Cocycles D 1 := ⟨k.value - F.f 1 a.value, by
    change D.d 1 2 (k.value - F.f 1 a.value) = 0
    rw [map_sub, square, a.law, k.law, map_neg, sub_self]⟩
  obtain ⟨z,b,hw⟩ := (surjective_iff F 0).mp
    ((iso_iff 1 (homologyMap F 1)).mp h₁).2 w
  let x : Object C δ := ⟨a.value + z.val, by
    rw [map_add, a.law, show C.d 1 2 z.val = 0 from z.property, add_zero]⟩
  refine ⟨x,⟨asIso (show (compare F δ).obj x ⟶ k from ⟨b,?_⟩)⟩⟩
  change k.value = F.f 1 (a.value + z.val) + D.d 0 1 b
  rw [map_add, add_assoc, ← hw]
  exact (add_sub_cancel _ _).symm

include h₀ h₁ h₂ in
/-- The sufficient direction for the actual groupoids, including the
case where the target happens to be empty. -/
theorem sufficient (δ : C.X 2) (e : C.d 2 3 δ = 0) : (compare F δ).IsEquivalence where
  faithful := ⟨fun {_ _ f g} => faithful F h₀ f g⟩
  full := ⟨fun {a b} => full F h₀ h₁ a b⟩
  essSurj := ⟨essential F h₁ h₂ e⟩

end SHIGURE.Ariadne.Recovery
