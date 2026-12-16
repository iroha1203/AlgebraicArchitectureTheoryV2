import Formal.SHIGURE.Part4.Ariadne.LocalRepairRecovery
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-! # Restriction of actual repairs in Theorem 11.6

## Implementation notes

Realize the restricted solution and then verify that on every
retained edge both the lift and the operation are the given ones.
This identifies the resulting maps independently of coordinates.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W : Closed K} {H : Frame K R} {L : Layout K}

namespace LocalRepair

/-- Restrict a local repair to a smaller closed piece. -/
def restrict (A : LocalRepair H P W) (i : U.Sub W) : LocalRepair H P U :=
  (A.solve.restrict i).realize

/-- Recovering the restricted solution agrees with cochain restriction. -/
theorem solve_restrict (A : LocalRepair H P W) (i : U.Sub W) :
    (A.restrict i).solve = A.solve.restrict i :=
  LocalSolution.solve_realize _

/-- The actual operation is retained. -/
theorem restrict_op (A : LocalRepair H P W) (i : U.Sub W) (e : U.edges) :
    (A.restrict i).op e.val = A.op e.val :=
  (U.adjusted_apply R (A.solve.restrict i).h.val e).trans (congrFun A.adjusted_coord e.val)

/-- The unique chosen lift, not just its projection, is retained. -/
theorem restrict_lift (A : LocalRepair H P W) (i : U.Sub W) (e : U.edges) :
    (A.restrict i).lift e.val = A.lift e.val := by
  rw [← Repair.lift_iff R, ← A.factor, ← (A.restrict i).factor, A.restrict_op]

/-- Restriction of an independent global repair in the full scope. -/
def ofGlobal (A : Repair H L Set.univ) (U : Closed K) : LocalRepair H L.P U :=
  (LocalSolution.ofGlobal A.solve U).realize

/-- Global and local coordinates agree on the piece. -/
theorem solve_ofGlobal (A : Repair H L Set.univ) (U : Closed K) :
    (ofGlobal A U).solve = LocalSolution.ofGlobal A.solve U :=
  LocalSolution.solve_realize _

/-- The physical restriction from the ambient repair preserves every retained operation. -/
theorem ofGlobal_op (A : Repair H L Set.univ) (U : Closed K) (e : U.edges) :
    (ofGlobal A U).op e.val = A.op e.val :=
  (U.adjusted_cut R A.coord e).trans (congrFun A.adjusted_coord e.val)

/-- The ambient lift on the same edge is also preserved. -/
theorem ofGlobal_lift (A : Repair H L Set.univ) (U : Closed K) (e : U.edges) :
    (ofGlobal A U).lift e.val = A.lift e.val := by
  rw [← Repair.lift_iff R, ← A.factor, ← (ofGlobal A U).factor, ofGlobal_op]

end LocalRepair
end SHIGURE.Ariadne
