import Formal.SHIGURE.Part4.DeformationsObstructions.SquareLabel
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareHIso
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnSagaCompare

/-! # Evaluating the difference of actual lifts at a common vertex -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech CategoryTheory Opposite

variable (m : ℕ) [NeZero m]

/-- The original equation lifts with action by the generated quotient. -/
abbrev lifts := (Graph.localData (label m) cover).equationLifts

/-- Use the source-normalized local solutions, rather than a choice of roots. -/
def normalized : (lifts m).Choices := localLift m

/-- Read the unique translation between the restrictions by applying it
at the specified common vertex. -/
theorem read_difference (s : Simplex (Fin 4) 1) (v : Point (overlap U s).val) :
    coord m (A := overlap U s) v ((lifts m).difference (normalized m) s) =
      number m (s 1) v.val - number m (s 0) v.val := by
  let q := (lifts m).difference (normalized m) s
  let A := overlap U s
  have h := ((lifts m).unique (normalized m) s q).mpr rfl
  let x : graph.Lift (label m) A.val := (lifts m).endValue (normalized m) s 1
  let y : graph.Lift (label m) A.val := (lifts m).endValue (normalized m) s 0
  change y = graph.translate (label m) U (op A) q x at h
  have e := congrArg (fun z : graph.Lift (label m) A.val => z.val v) h
  change y.val v = (graph.translate (label m) U (op A) q x).val v at e
  rw [translate_apply] at e
  exact eq_sub_iff_add_eq.mpr e.symm

end SHIGURE.Rotation.Square
