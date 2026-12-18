import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorSurjective
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorInjective

/-! # The natural quasi-isomorphism of Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Under degreewise surjectivity the map of Appendix C.4 is a
quasi-isomorphism in the sense of mathlib. -/
theorem quasi (h : ∀ n q, Function.Surjective ((r n).f q)) :
    QuasiIso (limitToTotal D r) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap,ConcreteCategory.isIso_iff_bijective]
  exact ⟨comparison_injective D r h i,comparison_surjective D r h i⟩

/-- The induced isomorphism on cohomology retains the original comparison. -/
def cohomologyIso (h : ∀ n q, Function.Surjective ((r n).f q)) (i : ℤ) :
    (limitComplex D r).homology i ≅ (totalComplex D r).homology i := by
  haveI := quasi D r h
  exact asIso (homologyMap (limitToTotal D r) i)

end SHIGURE.Milnor
