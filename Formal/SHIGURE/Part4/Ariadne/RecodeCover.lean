import Formal.SHIGURE.Part4.Ariadne.RecodeData
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Actual coordinate systems for comparing covers in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Unify

/-- Coordinates on a single closed region without imposing permissions. -/
def localChart (C : Chart k L H) : Coding (LocalRepair H L.P C.U) C.Obj where
  put := C.put
  get := C.get
  put_get := forward_backward k C.lin L C.O C.U H C.fixed C.lift
  get_put := backward_forward k C.lin L C.O C.U H C.fixed C.lift

/-- Use (11.8) to read the same actual groupoid for any closed cover. -/
def charts (C : J → Chart k L H)
    (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
    (cover : Closed.Covers (fun i => (C i).U)) (S : Set L.Candidate) :
    Coding (Repair H L S) (Glue C S) where
  put := coordinates C outside S
  get := recover C outside cover S
  put_get := coordinates_recover C outside cover S
  get_put := recover_coordinates C outside cover S

end SHIGURE.Ariadne.Recode
