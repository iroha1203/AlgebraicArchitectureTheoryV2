import Formal.SHIGURE.Part4.DeformationsObstructions.PatchAway

/-! # Coordinates on the standard chart of Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

/-- Read the complete tuple of variables at a chart point. -/
def values (f : Chart F e →ₐ[B] R) : V → R := restrict F e f ∘ coords F

/-- Every relation vanishes on a chart point. -/
theorem zero (f : Chart F e →ₐ[B] R) (i : Fin n) : aeval (values F e f) (F i) = 0 :=
  solves F _ i

/-- The selected minor evaluates to a unit. -/
theorem regular (f : Chart F e →ₐ[B] R) : IsUnit (minor F e (values F e f)) := by
  rw [values,← map_delta]
  exact unit F e f

/-- Equality on variables suffices even after localization. -/
theorem values_injective : Function.Injective (values F e (R := R)) :=
  fun _ _ h => restrict_injective F e (base_ext F h)

/-- Construct a chart point from all the equations and the minor condition. -/
def point (x : V → R) (h : ∀ i, aeval x (F i) = 0) (hu : IsUnit (minor F e x)) :
    Chart F e →ₐ[B] R :=
  extend F e (descend F x h) (by rw [map_delta,show descend F x h ∘ coords F = x from
    funext (descend_apply F x h)]; exact hu)

/-- The constructed point has all prescribed coordinates. -/
theorem values_point (x : V → R) (h : ∀ i, aeval x (F i) = 0)
    (hu : IsUnit (minor F e x)) : values F e (point F e x h hu) = x := by
  rw [values,point,restrict_extend]
  exact funext (descend_apply F x h)

/-- Evaluation commutes with a change of test ring. -/
theorem values_comp {S : Type t} [CommRing S] [Algebra B S] (g : R →ₐ[B] S)
    (f : Chart F e →ₐ[B] R) : values F e (g.comp f) = g ∘ values F e f := rfl

end SHIGURE.SmoothPatch
