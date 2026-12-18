import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

/-! # The comparison criterion following Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory CategoryTheory.Limits

/-- The actual mapping cone, with its distinguished triangle in the
homotopy category, detects quasi-isomorphisms. -/
theorem cone_iff {A : Type u} [Category.{v} A] [Abelian A]
    {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    QuasiIso f ↔ ∀ i, IsZero ((CochainComplex.mappingCone f).homology i) := by
  change HomologicalComplex.quasiIso A (ComplexShape.up ℤ) f ↔ _
  rw [← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W]
  refine ((HomotopyCategory.subcategoryAcyclic A).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).trans ?_
  refine (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt
    (CochainComplex.mappingCone f)).trans ?_
  exact forall_congr' fun i => HomologicalComplex.exactAt_iff_isZero_homology _ _

end SHIGURE.Milnor
