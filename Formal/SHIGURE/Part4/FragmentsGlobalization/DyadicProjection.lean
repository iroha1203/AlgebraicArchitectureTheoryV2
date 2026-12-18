import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicLift

/-! # The short exact sequence of the primitive extension -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating
namespace Extension
variable (a : ℕ → ℤ)

/-- Forget the integer coordinate and evaluate the dyadic fraction. -/
def quotient : E a →ₗ[ℤ] away 2 :=
  (LinearMap.range (relations a)).liftQ (fraction.comp (LinearMap.snd _ _ _)) (by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun fraction_comp x)

/-- On representatives only the finite part contributes. -/
theorem quotient_project (m : ℤ) (x : F ℤ) :
    quotient a (project a (m,x)) = fraction x := rfl

/-- The map realizes the original augmentation on the lifted generators. -/
theorem quotient_section (x : F ℤ) : quotient a (sectionMap a x) = fraction x := rfl

/-- Exactness uses exactly the relations in the free resolution. -/
theorem exact_pair : Function.Exact (includeInt a) (quotient a) := by
  intro q
  constructor
  · obtain ⟨⟨m,x⟩,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (relations a)) q
    intro h
    obtain ⟨y,rfl⟩ := (Dyadic.exact x).mp h
    change ∃ z, includeInt a z = project a (m,b ℤ y)
    exact ⟨m + evaluate a y,by rw [map_add,project_pair,obstruction]⟩
  · rintro ⟨m,rfl⟩
    exact map_zero fraction

open CategoryTheory

/-- The sequence of integer modules represented by the primitive constants. -/
def sequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (includeInt a)) (ModuleCat.ofHom (quotient a))
    (ModuleCat.hom_ext (LinearMap.ext fun i => (exact_pair a).apply_apply_eq_zero i))

/-- The quotient is the localization, even in the nonsplit case. -/
theorem short_exact : (sequence a).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (exact_pair a)
  mono_f := (ModuleCat.mono_iff_injective _).mpr (mono a)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr fun r => by
    obtain ⟨x,hx⟩ := onto r
    exact ⟨sectionMap a x,hx⟩

end Extension

end SHIGURE.Dyadic
