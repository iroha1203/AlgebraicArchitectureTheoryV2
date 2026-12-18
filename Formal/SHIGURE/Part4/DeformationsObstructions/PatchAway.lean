import Formal.SHIGURE.Part4.DeformationsObstructions.PatchMinor
import Mathlib.RingTheory.Localization.Basic

/-! # Localization at the chosen minor in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

/-- The standard chart A₀[1/Δ]. -/
abbrev Chart := Localization.Away (delta F e)

/-- Restrict a chart point along the canonical map. -/
def restrict (f : Chart F e →ₐ[B] R) : Base F →ₐ[B] R :=
  f.comp (IsScalarTower.toAlgHom B _ _)

/-- The chosen minor is a unit under every chart point. -/
theorem unit (f : Chart F e →ₐ[B] R) :
    IsUnit (restrict F e f (delta F e)) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Chart F e) (delta F e)).map f

/-- The original point is determined by its restriction. -/
theorem restrict_injective : Function.Injective
    (restrict F e (R := R)) := by
  intro f g h
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (delta F e))
  exact RingHom.ext fun x => DFunLike.congr_fun h x

/-- The point on the localization induced from a point on A₀. -/
def extend (g : Base F →ₐ[B] R) (h : IsUnit (g (delta F e))) : Chart F e →ₐ[B] R :=
  IsLocalization.liftAlgHom (f := g) (fun y : Submonoid.powers (delta F e) => by
    obtain ⟨m,hm⟩ := y.property
    rw [← hm,map_pow]
    exact h.pow m)

/-- Extension realizes the original point. -/
theorem restrict_extend (g : Base F →ₐ[B] R) (h : IsUnit (g (delta F e))) :
    restrict F e (extend F e g h) = g := by
  apply AlgHom.ext
  intro x
  exact IsLocalization.lift_eq _ x

end SHIGURE.SmoothPatch
