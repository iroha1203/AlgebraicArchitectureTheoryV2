import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowExtend
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSum

/-! # The horizontal differential in the product rows after (12.3) -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Cone
universe u v w t z r
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {M : Coeff.{u,v,w} U} {Y : Ab.{r}} {cut : ∀ A, Y →+ sections M A} {n : ℕ}

namespace Coordinates
variable (P : Coordinates.{u,v,w,t,z,r} M Y cut)

/-- Each term of the Čech differential reads the original face entry
on the simplex of indices containing the cell. -/
theorem piece_component (x : Cochains M n) (s : Simplex I (n+1)) (k : Fin (n+2))
    (j : P.J) (hs : Supported (P.support j) s) :
    P.piece s (component M s k x) ⟨j,hs⟩ = P.read x j (face s k) (hs.face k) :=
  P.piece_res_face s k (x (face s k)) j hs

/-- The horizontal differential of Section 12.4 acts independently on
each cell, with the same ordering and signs as the simplex contraction. -/
theorem read_delta (x : Cochains M n) (j : P.J) :
    P.read (delta M n x) j = d (P.read x j) := by
  funext s hs
  let ev : sections M (overlap U s) →+ P.G j :=
    (Pi.evalAddMonoidHom (fun a : {a // Supported (P.support a) s} => P.G a.val)
      ⟨j,hs⟩).comp (P.piece s).toAddMonoidHom
  change ev (delta M n x s) = _
  rw [delta_apply, map_sum, d_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ)^k.val • ·) (P.piece_component x s k j hs)

end Coordinates

end SHIGURE.Cech
