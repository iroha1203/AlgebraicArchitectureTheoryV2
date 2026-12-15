import Formal.SHIGURE.Part4.HomologicalFoundations.GridBasic
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Functor.Currying

/-! # The alternating double complex of a bisimplicial module (C.1)

## Implementation notes

For the transitivity comparison in C.1 we keep both simplicial degrees visible.
Taking the vertical alternating complex first makes each horizontal face a chain map,
so the second application of the same functor supplies commuting differentials.
Passing to the diagonal at this step would lose the individual rows and columns.
-/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory AlgebraicTopology Opposite Simplicial
open scoped CategoryTheory.Prod
universe u

variable (R : Type u) [CommRing R]

/-- The unnormalized double complex for the bisimplicial modules of C.1 over a
commutative ring. The first simplex coordinate is the horizontal chain degree. -/
def alternating :
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R) ⥤ Grid R :=
  Functor.curry (C := SimplexCategoryᵒᵖ) (D := SimplexCategoryᵒᵖ) (E := ModuleCat.{u} R) ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (alternatingFaceMapComplex (ModuleCat.{u} R)) ⋙
    alternatingFaceMapComplex (ChainComplex (ModuleCat.{u} R) ℕ)

variable (X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R)

/-- Evaluation of the C.1 alternating double complex retains the original module
at each pair of simplex degrees. -/
theorem alternating_obj_cell (i j : ℕ) :
    ((alternating R).obj X).cell i j = X.obj (op ⦋i⦌, op ⦋j⦌) := rfl

/-- The C.1 alternating functor acts componentwise on a bisimplicial morphism. -/
theorem alternating_map_f_f {X Y : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R}
    (η : X ⟶ Y) (i j : ℕ) :
    (((alternating R).map η).f i).f j = η.app (op ⦋i⦌, op ⦋j⦌) := rfl

/-- In each row of the C.1 double complex, the horizontal differential uses
the faces of the first simplex and fixes the second simplex. -/
theorem alternating_obj_h (i j : ℕ) :
    ((alternating R).obj X).h i j =
      ∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) •
        (X.map ((SimplexCategory.δ k).op ×ₘ 𝟙 (op ⦋j⦌))).hom := by
  let Y : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ) :=
    Functor.curry.obj X ⋙ alternatingFaceMapComplex (ModuleCat.{u} R)
  change (HomologicalComplex.Hom.fAddMonoidHom j
    (((alternatingFaceMapComplex _).obj Y).d (i + 1) i)).hom = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, map_sum]
  refine (ModuleCat.hom_sum _ _).trans ?_
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- In each column of the C.1 double complex, the vertical differential uses
the faces of the second simplex and fixes the first simplex. -/
theorem alternating_obj_v (i j : ℕ) :
    ((alternating R).obj X).v i j =
      ∑ k : Fin (j + 2), (-1 : ℤ) ^ (k : ℕ) •
        (X.map (𝟙 (op ⦋i⦌) ×ₘ (SimplexCategory.δ k).op)).hom := by
  let Y : SimplicialObject (ModuleCat.{u} R) := (Functor.curry.obj X).obj (op ⦋i⦌)
  change (((alternatingFaceMapComplex _).obj Y).d (j + 1) j).hom = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
  refine (ModuleCat.hom_sum _ _).trans ?_
  exact Finset.sum_congr rfl fun _ _ => rfl

end SHIGURE.Transitivity.Grid
