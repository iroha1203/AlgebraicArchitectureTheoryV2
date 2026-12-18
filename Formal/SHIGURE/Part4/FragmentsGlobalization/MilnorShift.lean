import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorAssemble
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDistribute

/-! # The product comparison intertwines the two shift differences in (13.2) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- The actual cohomology of the product is the product of the cohomologies. -/
def productIso (i : ℤ) :
    (productComplex D r).homology i ≃ₗ[R] (cohomology D r i).Sections :=
  LinearEquiv.ofBijective (read D r i) ⟨read_injective D r i,read_surjective D r i⟩

/-- The induced endomorphism is precisely the shift difference of the
cohomology tower, even for arbitrary transition maps. -/
theorem read_shift (i : ℤ) (x : (productComplex D r).homology i) :
    read D r i (homologyMap (phiComplex D r) i x) =
      (cohomology D r i).phi (read D r i x) := by
  obtain ⟨z,rfl⟩ := project_onto _ _ x
  rw [project_map]
  funext n
  rw [read_project]
  change _ = Sub.sub (α := (D n).homology i) (read D r i (project _ i z) n)
    (homologyMap (r n) i (read D r i (project _ i z) (n+1)))
  rw [read_project,read_project,project_map]
  change _ = project (D n) i _ - project (D n) i _
  rw [← map_sub]
  rfl

/-- A class lies in the shift kernel exactly when its stage classes are
compatible. The comparison here retains the actual projection maps. -/
theorem compatible_iff (i : ℤ) (x : (productComplex D r).homology i) :
    homologyMap (phiComplex D r) i x = 0 ↔
      read D r i x ∈ (cohomology D r i).L := by
  rw [← (read_injective D r i).eq_iff,read_shift,map_zero]
  rfl

end SHIGURE.Milnor
