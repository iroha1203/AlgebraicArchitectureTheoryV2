import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeGrid

/-! # Returning to the original absolute differentials (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Grid AlgebraicTopology Opposite Simplicial

/-- At a tower the two faces have the same evaluation. -/
theorem equalize (T : Tower A) :
    ((Third.forms A).obj T).δ (0 : Fin 2) ≫ Third.augmentation T =
      ((Third.forms A).obj T).δ (1 : Fin 2) ≫ Third.augmentation T := by
  have h := congrArg (Tower.absolute A).map (Third.parallel T 0 1)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- The new vertical differential dies after projection. -/
theorem dies (T : Tower A) :
    (((Third.chain A).obj T).d 1 0) ≫ Third.augmentation T = 0 := by
  change (((alternatingFaceMapComplex _).obj ((Third.forms A).obj T)).d 1 0) ≫ _ = _
  rw [alternatingFaceMapComplex_obj_d]
  simp [AlternatingFaceMapComplex.objD, Fin.sum_univ_two, equalize]

variable (X : SimplicialObject (Tower A))

/-- Naturality of the augmentation in the old simplicial variable. -/
def returnMap : line X 0 ⟶ X ⋙ Tower.absolute A where
  app j := Third.augmentation (X.obj j)
  naturality _ _ g := Third.edge_natural (X.map g)

/-- Read degree zero of the new resolution in each old degree. -/
def front (j : ℕ) : ((double A).obj X).cell j 0 →ₗ[A] ((original A).obj X).X j :=
  ((returnMap X).app (op ⦋j⦌)).hom

/-- The evaluation commutes with the old differential. -/
theorem front_h (j : ℕ) (x : ((double A).obj X).cell (j+1) 0) :
    front X j (((double A).obj X).h j 0 x) =
      ((original A).obj X).d (j+1) j (front X (j+1) x) := by
  rw [line_d]
  exact ConcreteCategory.congr_hom
    (((alternatingFaceMapComplex _).map (returnMap X)).comm (j+1) j).symm x

/-- The differential from the new degree one is killed. -/
theorem front_v (j : ℕ) (x : ((double A).obj X).cell j 1) :
    front X j (((double A).obj X).v j 0 x) = 0 :=
  ConcreteCategory.congr_hom (dies (X.obj (op ⦋j⦌))) x

/-- The first projection from the inner total. -/
def toOriginal : ((double A).obj X).total ⟶ (original A).obj X :=
  augment (K := (double A).obj X) (C := (original A).obj X) (front X) (front_h X) (front_v X)

end SHIGURE.Transitivity.Bridge
