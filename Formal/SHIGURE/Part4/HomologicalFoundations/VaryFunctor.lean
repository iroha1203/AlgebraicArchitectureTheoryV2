import Formal.SHIGURE.Part4.HomologicalFoundations.VaryStage

/-! # Functor laws for changing rings in the standard resolution (C.1) -/

namespace SHIGURE.PolynomialResolution
universe u
variable {k l r : Type u} [CommRing k] [CommRing l] [CommRing r]
  (A : CommAlgCat.{u} k) (B : CommAlgCat.{u} l) (T : CommAlgCat.{u} r)

/-- Applying identity maps to the coefficient ring and target fixes all stages. -/
theorem vary_id (n : ℕ) :
    vary A A (RingHom.id k) (RingHom.id A) n = RingHom.id (stage A n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply stage_ring_ext A
    · intro x
      rw [vary_C]
      rfl
    · intro x
      rw [vary_name, ih]
      rfl

/-- The change of both rings respects composition, before or after
imposing the compatibility with augmentation. -/
theorem vary_comp (g : k →+* l) (f : A →+* B) (g' : l →+* r) (f' : B →+* T) (n : ℕ) :
    (vary B T g' f' n).comp (vary A B g f n) = vary A T (g'.comp g) (f'.comp f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply stage_ring_ext A
    · intro x
      rw [RingHom.comp_apply, vary_C, vary_C, vary_C]
      rfl
    · intro x
      rw [RingHom.comp_apply, vary_name, vary_name, vary_name, ← ih]
      rfl

end SHIGURE.PolynomialResolution
