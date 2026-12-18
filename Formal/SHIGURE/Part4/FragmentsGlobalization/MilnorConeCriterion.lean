import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorCone
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorShort
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorOriginal

/-! # The comparison condition after Theorem 13.5 for the actual map -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)
variable {C : CochainComplex (ModuleCat.{v} R) ℤ} (p : ∀ n, C ⟶ D n)
  (hp : ∀ n, p (n+1) ≫ r n = p n)
open CategoryTheory.Limits

/-- Nonzero cone cohomology in any degree prevents the identification
of the two middle terms by this comparison. -/
theorem obstruction (i : ℤ)
    (h : ¬ IsZero ((CochainComplex.mappingCone (toTotal D r p hp)).homology i)) :
    ¬ QuasiIso (toTotal D r p hp) := fun e => h ((cone_iff _).mp e i)

/-- When the cone cohomology vanishes, use the very same comparison
even without assumptions on the individual transition maps. -/
theorem cone_exact
    (h : ∀ j, IsZero ((CochainComplex.mappingCone (toTotal D r p hp)).homology j)) (i : ℤ) :
    letI : QuasiIso (toTotal D r p hp) := (cone_iff _).mpr h
    (originalSequence D r (toTotal D r p hp) i).ShortExact := by
  letI : QuasiIso (toTotal D r p hp) := (cone_iff _).mpr h
  exact short_original D r (toTotal D r p hp) i

end SHIGURE.Milnor
