import Formal.SHIGURE.Part4.DeformationsObstructions.SquareCover
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateData

/-! # Actual local choices on the four-cycle -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

variable (m : ℕ)

/-- Only the edge from three back to zero advances the state. -/
def label (e : Fin 4) : ZMod m := if e = 3 then 1 else 0

/-- Source-normalized local reading on an individual edge. -/
def number (e v : Fin 4) : ZMod m := if v = e then 0 else label m e

/-- Read zero at the beginning of each directed edge. -/
theorem source (e : Fin 4) : number m e e = 0 := if_pos rfl

/-- Read the prescribed increment at its other end. -/
theorem target (e : Fin 4) : number m e (e+1) = label m e := if_neg (different e).symm

/-- The local family satisfies the actual equation on its whole region. -/
def localLift (s : Simplex (Fin 4) 0) : graph.Lift (label m) (overlap U s).val := by
  refine ⟨fun v => number m (s 0) v.val,fun e he hs ht => ?_⟩
  have h := (edge_iff e (s 0)).mp (he 0)
  change number m (s 0) (e+1) - number m (s 0) e = label m e
  rw [h,target,source,sub_zero]

/-- Reconstruct actual powers of the primitive permutation on every edge. -/
def localState [NeZero m] (s : Simplex (Fin 4) 0) : graph.State (label m) (overlap U s).val :=
  graph.recover (label m) _ (localLift m s)

/-- Comparison at zero recovers exactly the chosen equation lifts. -/
theorem comparison [NeZero m] (s : Simplex (Fin 4) 0) :
    graph.evaluateState (label m) _ (localState m s) = localLift m s :=
  (graph.states (label m) (overlap U s).val).apply_symm_apply (localLift m s)

end SHIGURE.Rotation.Square
