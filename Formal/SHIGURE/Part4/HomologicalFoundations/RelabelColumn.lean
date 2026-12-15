import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelVertex
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelExact

/-! # Augmentation in the original vertical direction (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Third AlgebraicTopology Opposite Simplicial
variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- The original vertical resolution in fixed horizontal degree i. -/
def vertical (i : ℕ) : SimplicialObject (Tower A) :=
  (Functor.curry.obj (resolution f)).obj (op ⦋i⦌)

/-- Hold the new degree n fixed and vary the original vertical degree. -/
def column (i n : ℕ) : SimplicialObject (ModuleCat.{u} A) :=
  vertical f i ⋙ forms A ⋙ (evaluation _ _).obj (op ⦋n⦌)

/-- The augmentation from the original vertical vertex to the new free
resolution of A, retaining the entire new simplicial direction. -/
def arrow (i : ℕ) :
    (forms A).obj (pair f (i+1) 1) ⟶ (forms A).obj (basePoint A) :=
  (forms A).map (toPoint _)

/-- At each new degree the augmentation of absolute forms is onto. -/
theorem arrow_surjective (i n : ℕ) :
    Function.Surjective ((arrow f i).app (op ⦋n⦌)).hom := by
  intro x
  refine ⟨((Tower.absolute A).map (split f (i+1) n)).hom x, ?_⟩
  have h := congrArg (Tower.absolute A).map (split_lift f (i+1) n)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  exact ConcreteCategory.congr_hom h x

end SHIGURE.Transitivity.Relabel
