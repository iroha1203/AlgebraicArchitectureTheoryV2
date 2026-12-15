import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyConstant

/-! # Removing the constant simplicial direction in the absolute comparison (C.1)

## Implementation notes

The second augmentation leaves a constant simplicial family of chain complexes.
Projecting its total onto horizontal degree zero keeps the source of the
comparison in the same totalization as the two augmentations. Normalizing
the constant direction first would require a separate comparison of totals.
-/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open CategoryTheory AlgebraicTopology AlternatingFaceMapComplex
universe u
variable {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ)

/-- The double complex underlying the constant family in the C.1 comparison. -/
private abbrev constantGrid : Grid R :=
  (alternatingFaceMapComplex _).obj ((Functor.const SimplexCategoryᵒᵖ).obj C)

/-- Evaluating the alternating sum in a row gives the differential of
the constant simplicial module on the corresponding term of `C`. -/
private theorem constantGrid_h (i j : ℕ) :
    (constantGrid C).h i j =
      (objD ((Functor.const SimplexCategoryᵒᵖ).obj (C.X j)) i).hom := by
  let Y := (Functor.const SimplexCategoryᵒᵖ).obj C
  change (HomologicalComplex.Hom.fAddMonoidHom j
    (((alternatingFaceMapComplex _).obj Y).d (i+1) i)).hom = _
  rw [alternatingFaceMapComplex_obj_d, objD, objD, map_sum]
  rfl

/-- The first two faces cancel, so the identity augments each row exactly. -/
private theorem constantGrid_zero (j : ℕ) :
    Function.Exact ((constantGrid C).h 0 j) (LinearMap.id : C.X j →ₗ[R] C.X j) := by
  have h : (constantGrid C).h 0 j = 0 := by
    rw [constantGrid_h,
      Grid.constant_zero ((Functor.const SimplexCategoryᵒᵖ).obj (C.X j)) (fun _ _ => rfl)]
    rfl
  rw [h]
  intro x
  simp
  exact eq_comm

/-- The first degeneracy of the constant module contracts each row
in positive horizontal degrees. -/
private theorem constantGrid_positive (j i : ℕ) :
    Function.Exact ((constantGrid C).h (i+1) j) ((constantGrid C).h i j) := by
  rw [constantGrid_h, constantGrid_h]
  exact Grid.constant_exact ((Functor.const SimplexCategoryᵒᵖ).obj (C.X j)) (fun _ _ => rfl) i

/-- Project the total in the absolute comparison of C.1 onto the original
complex by reading its horizontal degree zero component. -/
def collapse : (Grid.assemble R).obj ((Functor.const SimplexCategoryᵒᵖ).obj C) ⟶ C :=
  Grid.rowAugment (K := constantGrid C) (C := C) (fun _ => LinearMap.id)
    (fun _ _ => rfl) (fun j => (constantGrid_zero C j).apply_apply_eq_zero)

/-- Exactness of the augmented constant rows recovers the homology of
the original complex at the end of the C.1 comparison. -/
theorem collapse_quasiIso : QuasiIso (collapse C) :=
  Grid.quasiIso_rowAugment (K := constantGrid C) (C := C) (fun _ => LinearMap.id)
    (fun _ _ => rfl) (fun _ => Function.surjective_id)
    (constantGrid_zero C) (constantGrid_positive C)

end SHIGURE.Transitivity.Bridge
