import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyAugment
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyConstant

/-! # Collapsing a constant direction of a bisimplicial module (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory AlgebraicTopology AlternatingFaceMapComplex Opposite Simplicial
universe u
variable {R : Type u} [CommRing R]
  (X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R)
  (h : ∀ i : ℕ, ∀ {a b} (f g : a ⟶ b), ((Functor.curry.obj X).obj (op ⦋i⦌)).map f =
    ((Functor.curry.obj X).obj (op ⦋i⦌)).map g)


include h in
/-- Exactness at vertical degree zero for the identity augmentation. -/
theorem axis_exact (i : ℕ) :
    Function.Exact (((alternating R).obj X).v i 0) (LinearMap.id : ((alternating R).obj X).cell i 0 →ₗ[R] ((alternating R).obj X).cell i 0) := by
  have hv : ((alternating R).obj X).v i 0 = 0 := by
    change ((((alternatingFaceMapComplex _).obj ((Functor.curry.obj X).obj
      (op ⦋i⦌))).d 1 0).hom) = _
    rw [alternatingFaceMapComplex_obj_d, constant_zero _ (h i)]
    rfl
  rw [hv]
  intro x
  simp
  exact eq_comm

include h in
/-- Exactness of the columns away from the horizontal axis. -/
theorem above_axis_exact (i j : ℕ) : Function.Exact (((alternating R).obj X).v i (j+1)) (((alternating R).obj X).v i j) := by
  let Y := (Functor.curry.obj X).obj (op ⦋i⦌)
  change Function.Exact (((alternatingFaceMapComplex _).obj Y).d (j+2) (j+1)).hom
    (((alternatingFaceMapComplex _).obj Y).d (j+1) j).hom
  rw [alternatingFaceMapComplex_obj_d, alternatingFaceMapComplex_obj_d]
  exact constant_exact Y (h i) j

/-- The collapse to the horizontal axis is evaluation at the bottom row. -/
def collapse (h : ∀ i : ℕ, ∀ {a b} (f g : a ⟶ b), ((Functor.curry.obj X).obj (op ⦋i⦌)).map f =
    ((Functor.curry.obj X).obj (op ⦋i⦌)).map g) : ((alternating R).obj X).total ⟶ ((alternating R).obj X).flip.X 0 :=
  augment (K := ((alternating R).obj X)) (C := ((alternating R).obj X).flip.X 0) (fun _ => LinearMap.id)
    (fun _ _ => rfl) (fun i => (axis_exact X h i).apply_apply_eq_zero)

/-- An arbitrary horizontal complex is recovered up to quasi-isomorphism
when the vertical direction has equal parallel maps. -/
theorem collapse_quasiIso : QuasiIso (collapse X h) :=
  quasiIso_augment (K := ((alternating R).obj X)) (C := ((alternating R).obj X).flip.X 0) (fun _ => LinearMap.id)
    (fun _ _ => rfl) (fun _ => Function.surjective_id) (axis_exact X h) (above_axis_exact X h)

end SHIGURE.Transitivity.Grid
