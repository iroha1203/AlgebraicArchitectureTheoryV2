import Formal.SHIGURE.Part4.HomologicalFoundations.GridAlternating
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyFlip

/-! # Alternating differentials on a fixed row (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory AlgebraicTopology Opposite Simplicial
universe u
variable {R : Type u} [CommRing R]
  (X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R) (j : ℕ)

/-- The simplicial row at vertical degree j. -/
abbrev row : SimplicialObject (ModuleCat.{u} R) :=
  (Functor.curry.obj X).flip.obj (op ⦋j⦌)

/-- Forming the alternating complex in both degrees and reading one row
recovers the alternating complex of that row. -/
def rowIso : ((alternating R).obj X).flip.X j ≅
    (alternatingFaceMapComplex _).obj (row X j) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i l (rfl : l+1 = i)
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    apply ModuleCat.hom_ext
    symm
    change ((alternating R).obj X).h l j = _
    rw [alternating_obj_h, alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
      ModuleCat.hom_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl)

end SHIGURE.Transitivity.Grid
