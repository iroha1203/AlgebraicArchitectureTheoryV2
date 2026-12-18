import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicNormal
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicFractions
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicInjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The free resolution of the dyadic localization -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating

open CategoryTheory

/-- A fraction can vanish only when the collected numerator is zero. -/
theorem exact : Function.Exact (b ℤ) fraction := by
  intro x
  constructor
  · intro hx
    obtain ⟨m,hm⟩ := collect ℤ x
    obtain ⟨a,y,rfl⟩ := hm m le_rfl
    have h : fraction (b ℤ y) = 0 := LinearMap.congr_fun fraction_comp y
    rw [map_add,h,add_zero] at hx
    have z := fraction_val a m
    rw [hx] at z
    have ha : (a : ℚ) / 2^m = 0 := z.symm
    have az : a = 0 := Int.cast_eq_zero.mp
      ((div_eq_zero_iff.mp ha).resolve_right (by positivity))
    exact ⟨y,by rw [az,zero_smul,zero_add]⟩
  · rintro ⟨y,rfl⟩
    exact LinearMap.congr_fun fraction_comp y

/-- The two free terms, augmented by evaluation of the fractions. -/
def resolution : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (b ℤ)) (ModuleCat.ofHom fraction)
    (ModuleCat.hom_ext fraction_comp)

/-- This resolution uses the actual kernel and quotient in integer modules. -/
theorem short_exact : resolution.ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr exact
  mono_f := (ModuleCat.mono_iff_injective _).mpr (injective ℤ)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr onto

end SHIGURE.Dyadic
