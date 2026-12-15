import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow

/-!
# Injectivity in the Tor sequence for a flat middle term (Theorem 12.9)

The same calculation gives the kernel description in degree one and
the dimension shift needed for a flat first variable.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory

universe u
variable {R : Type u} [CommRing R] (X : ModuleCat.{u} R)
  {S : ShortComplex (ModuleCat.{u} R)} (h : S.ShortExact) [Module.Flat R S.X₂]

/-- The preceding positive Tor vanishes by flatness of the middle term. -/
theorem delta_injective (n : ℕ) :
    Function.Injective (delta (resolution X) h n).hom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := (exact_before (resolution X) h n x).mp hx
  haveI := ModuleCat.subsingleton_of_isZero (tor_flat X S.X₂ n)
  rw [Subsingleton.elim y 0, map_zero]

/-- In degree one the boundary remains injective after identifying Tor₀
with the ordinary tensor. -/
theorem connecting_injective : Function.Injective (connecting X h).hom :=
  ((ModuleCat.mono_iff_injective (torZeroIso X S.X₁).hom).mp inferInstance).comp
    (delta_injective X h 0)

end SHIGURE.DerivedTensor
