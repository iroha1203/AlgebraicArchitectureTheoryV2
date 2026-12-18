import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorTransport

/-! # The short exact sequence (13.2) for a verified comparison -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)
variable {C : CochainComplex (ModuleCat.{v} R) ℤ}
  (e : C ⟶ totalComplex D r) [QuasiIso e]

/-- The three terms and the two maps of (13.2). -/
def originalSequence (i : ℤ) : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (ModuleCat.ofHom (includeClass D r e i)) (ModuleCat.ofHom (restrictClass D r e i))
    (ModuleCat.hom_ext (LinearMap.ext fun x => (exact_original D r e i).apply_apply_eq_zero x))

/-- A quasi-isomorphism suffices whether or not all transitions are onto. -/
theorem short_original (i : ℤ) : (originalSequence D r e i).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    (exact_original D r e i)
  mono_f := (ModuleCat.mono_iff_injective _).mpr
    ((identify D r e i).symm.injective.comp (left_injective D r i))
  epi_g := (ModuleCat.epi_iff_surjective _).mpr
    ((right_surjective D r i).comp (identify D r e i).surjective)

end SHIGURE.Milnor
