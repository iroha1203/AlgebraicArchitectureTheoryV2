import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnEdges
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdPair
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelPositive

/-! # Two resolutions in a fixed horizontal degree (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Grid AlgebraicTopology Opposite Simplicial

/-- Resolve every term again, taking alternating faces first in the new
direction and then in the original vertical direction. -/
def double (A : CommAlgCat.{u} k) : SimplicialObject (Tower A) ⥤ Grid A :=
  (Functor.whiskeringRight _ _ _).obj (Third.chain A) ⋙ alternatingFaceMapComplex _

/-- The original complex of absolute forms in the vertical direction. -/
def original (A : CommAlgCat.{u} k) :
    SimplicialObject (Tower A) ⥤ ChainComplex (ModuleCat.{u} A) ℕ :=
  (Functor.whiskeringRight _ _ _).obj (Tower.absolute A) ⋙ alternatingFaceMapComplex _

variable (X : SimplicialObject (Tower A))

/-- Fix the new degree and take the alternating complex in the old direction. -/
def line (n : ℕ) : SimplicialObject (ModuleCat.{u} A) :=
  X ⋙ Third.forms A ⋙ (evaluation _ _).obj (op ⦋n⦌)

/-- The horizontal differential of the double complex is computed
by alternating the faces of the original vertical resolution. -/
theorem line_d (j n : ℕ) :
    ((double A).obj X).h j n =
      (((alternatingFaceMapComplex _).obj (line X n)).d (j+1) j).hom := by
  let Y := X ⋙ Third.chain A
  change (HomologicalComplex.Hom.fAddMonoidHom n
    (((alternatingFaceMapComplex _).obj Y).d (j+1) j)).hom = _
  rw [alternatingFaceMapComplex_obj_d, alternatingFaceMapComplex_obj_d,
    AlternatingFaceMapComplex.objD, AlternatingFaceMapComplex.objD, map_sum]
  rfl

/-- The other differential comes directly from the new free resolution. -/
theorem layer_d (j n : ℕ) :
    ((double A).obj X).v j n =
      (((Third.chain A).obj (X.obj (op ⦋j⦌))).d (n+1) n).hom := rfl

end SHIGURE.Transitivity.Bridge
