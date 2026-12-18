import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorShort
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorOriginal

/-! # The original projections on cohomology in (13.2) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)
variable {C : CochainComplex (ModuleCat.{v} R) ℤ} (p : ∀ n, C ⟶ D n)
  (hp : ∀ n, p (n+1) ≫ r n = p n)

/-- Reading a coordinate after the canonical comparison gives the original
projection as a morphism of complexes. -/
theorem toTotal_coordinate (n : ℕ) :
    toTotal D r p hp ≫ totalFst D r ≫ coordinate D r n = p n := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

/-- The right map in (13.2) sends a class to its actual stage restrictions. -/
theorem restriction_apply [QuasiIso (toTotal D r p hp)] (i : ℤ) (x : C.homology i) (n : ℕ) :
    (restrictClass D r (toTotal D r p hp) i x).val n = homologyMap (p n) i x := by
  change (right D r i (homologyMap (toTotal D r p hp) i x)).val n = _
  rw [right_apply,← ModuleCat.comp_apply,← homologyMap_comp,← ModuleCat.comp_apply,
    ← homologyMap_comp,toTotal_coordinate]

end SHIGURE.Milnor
