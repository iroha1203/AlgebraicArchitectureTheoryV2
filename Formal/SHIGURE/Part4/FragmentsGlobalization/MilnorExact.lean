import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorLeft
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorRight

/-! # A short exact sequence for the derived inverse limit in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- The left map is induced by the second coordinate with the stated sign. -/
theorem left_mk (i : ℤ) (x : (productComplex D r).homology (i-1)) :
    left D r i (Submodule.Quotient.mk (read D r (i-1) x)) = connecting D r i x := by
  change connecting D r i ((productIso D r (i-1)).symm (productIso D r (i-1) x)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The image of the first derived limit is precisely the kernel of
the family of cohomology projections. -/
theorem exact_total (i : ℤ) : Function.Exact (left D r i) (right D r i) := by
  intro t
  rw [right_zero,exact_middle D r i t]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,left_mk D r i x⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (cohomology D r (i-1)).phi) z
    exact ⟨(productIso D r (i-1)).symm x,rfl⟩

/-- The sequence on the actual modules of (13.3). -/
def sequence (i : ℤ) : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (ModuleCat.ofHom (left D r i)) (ModuleCat.ofHom (right D r i))
    (ModuleCat.hom_ext (LinearMap.ext fun x => (exact_total D r i).apply_apply_eq_zero x))

/-- The version of (13.2) with derived inverse limit in the middle holds
for arbitrary transition maps. -/
theorem short_exact (i : ℤ) : (sequence D r i).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (exact_total D r i)
  mono_f := (ModuleCat.mono_iff_injective _).mpr (left_injective D r i)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (right_surjective D r i)

end SHIGURE.Milnor
