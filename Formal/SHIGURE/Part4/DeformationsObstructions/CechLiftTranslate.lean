import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftDifference

/-! # Changing the local choices in Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} {M : Coeff.{u,v,w} U}

namespace Lifts
variable (L : Lifts.{u,v,w,t} M)

/-- Translate each member by its component of the zero-cochain. -/
def translate (p : L.Choices) (a : Cochains M 0) : L.Choices :=
  letI := L.torsor
  fun s => a s +ᵥ p s

/-- Any other family of choices is a translation of the given one. -/
theorem exists_translate (p q : L.Choices) : ∃ a, L.translate p a = q := by
  letI := L.torsor
  exact ⟨fun s => q s -ᵥ p s,funext fun s => vsub_vadd _ _⟩

/-- On an intersection both corrections restrict along their own face. -/
theorem end_translate (p : L.Choices) (a : Cochains M 0) (s : Simplex I 1) (i : Fin 2) :
    letI := L.torsor
    L.endValue (L.translate p a) s i = component M s i a +ᵥ L.endValue p s i :=
  L.compatible _ _ _

/-- Changing the choices changes the difference by exactly the coboundary. -/
theorem difference_translate (p : L.Choices) (a : Cochains M 0) :
    L.difference (L.translate p a) = L.difference p + delta M 0 a := by
  letI := L.torsor
  funext s
  rw [Pi.add_apply,delta_zero]
  rw [difference_apply,difference_apply]
  rw [end_translate,end_translate,vsub_vadd_eq_vsub_sub,vadd_vsub_assoc,add_comm,add_sub_assoc]

end Lifts

end SHIGURE.Cech
