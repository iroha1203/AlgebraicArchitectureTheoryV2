import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeGrid

/-! # Projection to the standard resolution of the coefficient algebra (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Grid AlgebraicTopology Opposite Simplicial

/-- The alternating complex of absolute forms on the free resolution of A. -/
def standard (A : CommAlgCat.{u} k) : ChainComplex (ModuleCat.{u} A) ℕ :=
  (Third.chain A).obj (Relabel.basePoint A)

/-- Mapping a tower to A commutes with every tower map in each new degree. -/
private theorem back_natural {T U : Tower A} (g : T ⟶ U) (n : ℕ) :
    ((Third.chain A).map g).f n ≫ ((Third.chain A).map (Relabel.toPoint U)).f n =
      ((Third.chain A).map (Relabel.toPoint T)).f n := by
  have h := congrArg (Third.chain A).map (Relabel.toPoint_natural g)
  rw [Functor.map_comp] at h
  exact congrArg (fun m => HomologicalComplex.Hom.f m n) h

variable (X : SimplicialObject (Tower A))

/-- Map the resolution at the original vertex to the resolution of A. -/
def back (n : ℕ) : ((double A).obj X).cell 0 n →ₗ[A] (standard A).X n :=
  (((Third.chain A).map (Relabel.toPoint (X.obj (op ⦋0⦌)))).f n).hom

/-- The comparison at the vertex is a chain map in the new direction. -/
theorem back_v (n : ℕ) (x : ((double A).obj X).cell 0 (n+1)) :
    back X n (((double A).obj X).v 0 n x) =
      (standard A).d (n+1) n (back X (n+1) x) := by
  rw [layer_d]
  exact ConcreteCategory.congr_hom
    (((Third.chain A).map (Relabel.toPoint (X.obj (op ⦋0⦌)))).comm (n+1) n).symm x

/-- The two original faces agree after projection, so their difference vanishes. -/
theorem back_h (n : ℕ) (x : ((double A).obj X).cell 1 n) :
    back X n (((double A).obj X).h 0 n x) = 0 := by
  let e : (line X n) _⦋0⦌ ⟶ (standard A).X n :=
    ((Third.chain A).map (Relabel.toPoint (X.obj (op ⦋0⦌)))).f n
  have he : (line X n).δ (0 : Fin 2) ≫ e = (line X n).δ (1 : Fin 2) ≫ e :=
    (back_natural (X.δ (0 : Fin 2)) n).trans (back_natural (X.δ (1 : Fin 2)) n).symm
  have hz : ((alternatingFaceMapComplex _).obj (line X n)).d 1 0 ≫ e = 0 := by
    rw [alternatingFaceMapComplex_obj_d]
    simp [AlternatingFaceMapComplex.objD, Fin.sum_univ_two, he]
  rw [line_d]
  exact ConcreteCategory.congr_hom hz x

/-- Projection from the inner total to the standard complex. -/
def toStandard : ((double A).obj X).total ⟶ standard A :=
  rowAugment (K := (double A).obj X) (C := standard A) (back X) (back_v X) (back_h X)

/-- Only the component at the original vertex contributes to the projection. -/
theorem toStandard_apply (n : ℕ) (x : ((double A).obj X).diagonal n) :
    (toStandard X).f n x = back X n (x.val 0 n) :=
  rowAugment_apply (K := (double A).obj X) (C := standard A) (back X)
    (back_v X) (back_h X) n x

/-- The projection is natural in the original simplicial tower. -/
theorem toStandard_natural {X Y : SimplicialObject (Tower A)} (g : X ⟶ Y) :
    totalMap ((double A).map g) ≫ toStandard Y = toStandard X := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply DFunLike.ext
  intro x
  change (toStandard Y).f n (onDiagonal ((double A).map g) n x) = (toStandard X).f n x
  rw [toStandard_apply, toStandard_apply, onDiagonal_apply]
  exact ConcreteCategory.congr_hom (back_natural (g.app (op ⦋0⦌)) n)
    ((show ((double A).obj X).diagonal n from x).val 0 n)

end SHIGURE.Transitivity.Bridge
