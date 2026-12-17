import Formal.SHIGURE.Part4.Ariadne.CompareLowData

/-! # The degree-zero condition in Theorem 11.22 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open HomologicalComplex
variable (F : C ⟶ D)

/-- Identify the zero-th group with the actual closed labels. -/
def zeroClasses (C : CochainComplex Ab.{u} ℕ) : Cocycles C 0 ≃+ C.homology 0 :=
  AddEquiv.ofBijective (project C 0) ⟨project_injective C, project_onto C 0⟩

/-- The map on stabilizers in these coordinates. -/
theorem zero_map (a : Cocycles C 0) :
    onCycles F 0 a = (zeroClasses D).symm (homologyMap F 0 (zeroClasses C a)) :=
  (zeroClasses D).eq_symm_apply.mpr (project_map F 0 a).symm

/-- An isomorphism in degree zero gives precisely a bijection on closed labels. -/
theorem zero_iff : IsIso (homologyMap F 0) ↔ Function.Bijective (onCycles F 0) := by
  rw [iso_iff]
  constructor
  · intro h
    rw [show ⇑(onCycles F 0) = (zeroClasses D).symm ∘ homologyMap F 0 ∘ zeroClasses C
      from funext (zero_map F)]
    exact (zeroClasses D).symm.bijective.comp (h.comp (zeroClasses C).bijective)
  · intro h
    have e : ⇑(homologyMap F 0) = zeroClasses D ∘ onCycles F 0 ∘ (zeroClasses C).symm := by
      funext a
      obtain ⟨z,rfl⟩ := (zeroClasses C).surjective a
      simp only [Function.comp_apply, AddEquiv.symm_apply_apply]
      exact project_map F 0 z
    rw [e]
    exact (zeroClasses D).bijective.comp (h.comp (zeroClasses C).symm.bijective)

end SHIGURE.Ariadne.Recovery
