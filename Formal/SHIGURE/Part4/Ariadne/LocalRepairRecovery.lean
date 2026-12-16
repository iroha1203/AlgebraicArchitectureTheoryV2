import Formal.SHIGURE.Part4.Ariadne.LocalRepairRatio
import Formal.SHIGURE.Part4.Ariadne.LocalRepairPlan

/-! # Recovering each local repair in (11.6) from its relative correction -/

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
variable (A : LocalRepair H P U)

/-- The local coordinates already vanish on the other edges. -/
theorem extend_coord :
    extend (fun e : Edge V => R.A e.2.1) U.edges (U.cut1 R A.coord) = A.coord := by
  funext e
  by_cases he : e ∈ U.edges
  · exact extend_mem _ _ he
  · exact (extend_out _ _ he).trans (A.coord_out e he).symm

/-- The padded operation on every edge is obtained from the retained coordinates. -/
theorem adjusted_cut_coord : U.adjusted R (U.cut1 R A.coord) = A.op := by
  rw [Closed.adjusted, A.extend_coord, A.adjusted_coord]

/-- Read a relative solution directly from the actual local lifts and face laws. -/
def solve : LocalSolution H P U where
  h := ⟨U.cut1 R A.coord, (mem_relative (fun e : Edge V => R.A e.2.1) P.edges _).mpr
    fun i hi => A.coord_fixed i.val hi⟩
  equation := (U.adjusted_iff H (U.cut1 R A.coord)).mp
    (by rw [A.adjusted_cut_coord]; exact A.face)

/-- All original lifts and operations are recovered. -/
theorem realize_solve : A.solve.realize = A := LocalRepair.ext A.adjusted_cut_coord

end LocalRepair

/-- Extraction on the retained edges recovers every solution, including its original support. -/
theorem LocalSolution.solve_realize (a : LocalSolution H P U) : a.realize.solve = a := by
  apply LocalSolution.ext
  apply Subtype.ext
  funext e
  apply R.cancel_act (Strong.first (R.base_strong e.val) (R.base_projected e.val))
  exact (congrFun a.realize.adjusted_coord e.val).trans (U.adjusted_apply R a.h.val e)

/-- The local correspondence for arbitrary closed pieces and all candidates allowed. -/
def localRepairEquiv (H : Frame K R) (P U : Closed K) :
    LocalRepair H P U ≃ LocalSolution H P U where
  toFun := LocalRepair.solve
  invFun := LocalSolution.realize
  left_inv := LocalRepair.realize_solve
  right_inv := LocalSolution.solve_realize

end SHIGURE.Ariadne
