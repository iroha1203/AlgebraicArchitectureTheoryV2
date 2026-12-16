import Formal.SHIGURE.Part4.Ariadne.ReassembleFull
import Formal.SHIGURE.Part4.Ariadne.RegionalGluing
import Formal.SHIGURE.Part4.Ariadne.RegionalMaps
import Formal.SHIGURE.Part4.Ariadne.RecodeCover
import Formal.SHIGURE.Part4.Ariadne.AssemblyScope

/-! # Reading the children of an intermediate region in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Reassemble
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Recode
variable {W : Closed K} {S T : Set L.Candidate}

/-- Use (11.9) and (11.10) on all permitted objects of an intermediate region. -/
def parent (D : Chart k L H) (S : Set L.Candidate) :
    Coding (Regional.Scoped H L D.U S) (D.Scoped S) :=
  full (localChart D) (Regional.Allowed L S) (D.Allowed S)
    (fun A => (Regional.put_allowed S D A).mpr)
    (fun a => (Regional.public_allowed S D a).mp)

variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (c : Closed.union (fun i => (C i).U) = W)

/-- The coordinate map on a child of W at any permission set. -/
def child (S : Set L.Candidate) (i : J) : Regional.Scoped H L W S ⥤ (C i).Obj :=
  ObjectProperty.ι (Regional.Allowed L S) ⋙
    Patch.restrict H L.P (Regional.inside _ c i) ⋙ (C i).put

/-- The child point recovers the restriction of the original operations. -/
theorem get_child (A : Regional.Scoped H L W S) (i : J) :
    (C i).get.obj ((child C c S i).obj A) = A.obj.restrict (Regional.inside _ c i) :=
  (C i).get_put _

/-- The child correction agrees with the parent's correction on each retained edge. -/
theorem child_value (A : Regional.Scoped H L W S) (i : J) (d : (C i).U.edges) :
    ((C i).get.obj ((child C c S i).obj A)).solve.h.val d =
      A.obj.solve.h.val ⟨d.val, (Regional.inside _ c i).2.1 d.property⟩ := by
  rw [get_child, Patch.edge_restrict]
  rfl

/-- Take the strict family of all children by restriction in the actual groupoid. -/
def family (A : Regional.Scoped H L W S) : Glue C S where
  point i := (child C c S i).obj A
  allowed i := (Regional.put_allowed S (C i) _).mpr
    ((Regional.allowed_iff _ c S A.obj).mp A.property i)
  agree := (agree_iff C outside _).mpr fun i j d hi hj =>
    (child_value C c A i ⟨d, hi⟩).trans (child_value C c A j ⟨d, hj⟩).symm

/-- The arrows of a parent restrict with no change in their vertex labels. -/
def children (S : Set L.Candidate) : Regional.Scoped H L W S ⥤ Glue C S where
  obj := family C outside c
  map f :=
    { part := fun i => (child C c S i).map f
      agree := fun _ _ _ _ _ => rfl }
  map_id _ := Assembly.Arrow.ext fun i => (child C c S i).map_id _
  map_comp f g := Assembly.Arrow.ext fun i => (child C c S i).map_comp f g

end SHIGURE.Ariadne.Reassemble
