import Formal.SHIGURE.Part4.Ariadne.RecodeCover
import Formal.SHIGURE.Part4.Ariadne.RecodeShift

/-! # Changing the section of an actual local chart in Theorem 11.7

## Implementation notes

Updating only the section keeps the same actual local repair groupoid,
public relation and internal kernel. The two actions (11.10) can differ,
so the comparison uses the recovery and coordinate functors of the two
charts even though the pairs (11.9) have the same type.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R}
  (C : Chart k L H)
  (s' : Blocks.Section (k := k) (X := Partition.Private k L C.O C.U R)
    (V := Space.C2 k L.P C.U R) (actual k C.lin L C.O C.U H C.fixed).D)

/-- Replace the lift of the internal image in (11.9) on the same region. -/
def withSection : Chart k L H := { C with lift := s' }

/-- Theorem 11.7, step 3. Changing the lift translates the private
coordinate by the difference of the two lifts of the same residual. -/
theorem change_section_point (a : C.Obj) :
    ((changeTo (localChart C) (localChart (withSection C s'))).obj a).point =
      (a.point.1, a.point.2 +
        sectionDifference (actual k C.lin L C.O C.U H C.fixed) C.lift s'
          (residual (actual k C.lin L C.O C.U H C.fixed) a.point.1)) :=
  shift_point (actual k C.lin L C.O C.U H C.fixed) C.lift s'
    ((localRepairEquiv H L.P C.U).trans (unsplit k C.lin L C.O C.U H C.fixed).symm)
    a.point

/-- Theorem 11.7, step 3. The full vertex label in (11.10) survives,
including labels of different automorphisms of the same point. -/
theorem change_section_label {a b : C.Obj} (f : a ⟶ b) :
    label ((changeTo (localChart C) (localChart (withSection C s'))).map f) = label f := rfl

/-- Theorem 11.7, step 3. Both sections recover the same actual edge
operations and the same commuting squares on this region. -/
theorem change_section_restore :
    changeTo (localChart C) (localChart (withSection C s')) ⋙ (withSection C s').get = C.get :=
  restore (localChart C) (localChart (withSection C s'))

end SHIGURE.Ariadne.Recode
