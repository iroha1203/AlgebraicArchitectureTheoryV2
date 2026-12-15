import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelColumn
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelFace

/-! # Exactness along the original vertical direction (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Third AlgebraicTopology Opposite Simplicial
variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A) (i n : ℕ)

/-- A column of towers, before applying the functor of absolute forms. -/
def raised : SimplicialObject (Tower A) :=
  vertical f i ⋙ resolve A ⋙ (evaluation _ _).obj (op ⦋n⦌)

/-- The original faces are lifted as tower maps in every new degree. -/
theorem raised_face {j : ℕ} (a : Fin (j+2)) :
    (raised f i n).δ a = lift (face f (i+1) a) (n+1) := rfl

variable (F : Tower A ⥤ ModuleCat.{u} A)

/-- First face identity after taking a module-valued functor. -/
theorem first (j : ℕ) :
    F.map (extra f (i+1) n j) ≫ SimplicialObject.δ (raised f i n ⋙ F) (0 : Fin (j+2)) = 𝟙 _ := by
  change _ ≫ F.map ((raised f i n).δ (0 : Fin (j+2))) = _
  rw [raised_face, ← Functor.map_comp, extra_face_zero, F.map_id]

/-- The second face in degree one recovers the augmentation. -/
theorem second :
    F.map (extra f (i+1) n 0) ≫ SimplicialObject.δ (raised f i n ⋙ F) (1 : Fin 2) =
      F.map (lift (toPoint (pair f (i+1) 1)) (n+1)) ≫ F.map (split f (i+1) n) := by
  change _ ≫ F.map ((raised f i n).δ (1 : Fin 2)) = _
  rw [raised_face, ← Functor.map_comp, extra_face_one, Functor.map_comp]

/-- Noninitial faces of higher degree give the remaining terms in the
alternating sum with opposite signs. -/
theorem later (j : ℕ) (a : Fin (j+2)) :
    F.map (extra f (i+1) n (j+1)) ≫ SimplicialObject.δ (raised f i n ⋙ F) a.succ =
      SimplicialObject.δ (raised f i n ⋙ F) a ≫ F.map (extra f (i+1) n j) := by
  change _ ≫ F.map ((raised f i n).δ a.succ) =
    F.map ((raised f i n).δ a) ≫ _
  rw [raised_face, raised_face, ← Functor.map_comp, extra_face_succ, Functor.map_comp]


/-- The two faces are identified after the augmentation to A. -/
theorem parallel_lift :
    SimplicialObject.δ (raised f i n ⋙ F) (0 : Fin 2) ≫
      F.map (lift (toPoint (pair f (i+1) 1)) (n+1)) =
    SimplicialObject.δ (raised f i n ⋙ F) (1 : Fin 2) ≫
      F.map (lift (toPoint (pair f (i+1) 1)) (n+1)) := by
  let G := resolve A ⋙ (evaluation _ _).obj (op ⦋n⦌) ⋙ F
  have h := congrArg G.map
    ((toPoint_natural ((vertical f i).δ (0 : Fin 2))).trans
      (toPoint_natural ((vertical f i).δ (1 : Fin 2))).symm)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- The augmentation kernel is exact before specializing the functor. -/
theorem raised_zero :
    Function.Exact (AlternatingFaceMapComplex.objD (raised f i n ⋙ F) 0).hom
      (F.map (lift (toPoint (pair f (i+1) 1)) (n+1))).hom :=
  initial_exact (raised f i n ⋙ F) _ (F.map (extra f (i+1) n 0))
    (F.map (split f (i+1) n)) (parallel_lift f i n F)
    (first f i n F 0) (second f i n F)

/-- The higher homology of the same complex vanishes. -/
theorem raised_succ (j : ℕ) :
    Function.Exact (AlternatingFaceMapComplex.objD (raised f i n ⋙ F) (j+1)).hom
      (AlternatingFaceMapComplex.objD (raised f i n ⋙ F) j).hom :=
  first_exact (raised f i n ⋙ F) j (F.map (extra f (i+1) n (j+1)))
    (F.map (extra f (i+1) n j)) (first f i n F (j+1)) (later f i n F j)

/-- The augmentation is exact at the vertex in every new degree. -/
theorem column_zero :
    Function.Exact (((alternatingFaceMapComplex _).obj (column f i n)).d 1 0).hom
      ((arrow f i).app (op ⦋n⦌)).hom := by
  rw [alternatingFaceMapComplex_obj_d]
  exact raised_zero f i n (Tower.absolute A)

/-- All higher cycles in this direction are boundaries, for every
choice of horizontal degree and additional free degree. -/
theorem column_succ (j : ℕ) :
    Function.Exact (((alternatingFaceMapComplex _).obj (column f i n)).d (j+2) (j+1)).hom
      (((alternatingFaceMapComplex _).obj (column f i n)).d (j+1) j).hom := by
  rw [alternatingFaceMapComplex_obj_d, alternatingFaceMapComplex_obj_d]
  exact raised_succ f i n (Tower.absolute A) j

end SHIGURE.Transitivity.Relabel
