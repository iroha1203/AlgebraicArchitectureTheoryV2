import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtClass

/-!
# Coboundaries in degrees zero and one (C.1)

In degree zero, a coboundary must factor through a zero object.
In degree one, it factors through the normalized differential from
one-forms in simplicial degree one to those in degree zero.
-/

namespace SHIGURE.Cotangent
open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M : ModuleCat.{u} A)

/-- The only coboundary in degree zero is the zero map. -/
theorem extClass_zero_iff (f : (full A).X 0 →ₗ[A] M)
    (hf : f.comp ((full A).d 1 0).hom = 0) :
    extClass A M 0 f hf = 0 ↔ f = 0 := by
  unfold extClass
  rw [map_eq_zero_iff _ (AddEquiv.injective _), CohomologyClass.mk_eq_zero_iff,
    Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by decide)]
  constructor
  · rintro ⟨g, hg⟩
    rw [(cochain_isZero_of_pos A 1 (by decide)).eq_of_src g 0, comp_zero] at hg
    exact (map_eq_zero_iff _ (componentEquiv A M 0).injective).mp hg.symm
  · rintro rfl
    exact ⟨0, by rw [comp_zero, map_zero]⟩

/-- Coboundaries in degree one come from functionals on normalized degree zero. -/
theorem extClass_one_iff (f : (full A).X 1 →ₗ[A] M)
    (hf : f.comp ((full A).d 2 1).hom = 0) :
    extClass A M 1 f hf = 0 ↔
      ∃ g : (full A).X 0 →ₗ[A] M, g.comp ((full A).d 1 0).hom = f := by
  unfold extClass
  rw [map_eq_zero_iff _ (AddEquiv.injective _), CohomologyClass.mk_eq_zero_iff,
    Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ (-((0 : ℕ) : ℤ)) (by decide)]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨g, rfl⟩ := (componentEquiv A M 0).surjective g
    rw [componentEquiv_d] at hg
    exact ⟨g, (componentEquiv A M 1).injective hg⟩
  · rintro ⟨g, rfl⟩
    exact ⟨componentEquiv A M 0 g, componentEquiv_d A M 1 0 g⟩

end SHIGURE.Cotangent
