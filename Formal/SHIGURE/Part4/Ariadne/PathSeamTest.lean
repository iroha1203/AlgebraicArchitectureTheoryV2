import Formal.SHIGURE.Part4.Ariadne.PathSeamData

/-! # A genuine excluded local repair in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver Piece

/-- A local shift by one solves all face equations on the left,
but does not satisfy the empty permission condition. -/
theorem not_frozen_left :
    ∃ a : LocalRepair diagram ends (part false),
      label ops ops Vertex.w (a.solve.h.val ⟨e1,rfl⟩) = 1 ∧ ¬ frozenAt (part false) a := by
  let r : LocalSolution diagram ends (part false) :=
    { h := ⟨fun d => (label ops ops d.val.2.1).symm 1,
        (mem_relative _ ends.edges _).mpr fun _ h => h.elim⟩
      equation := funext fun i => i.val.elim }
  have value : label ops ops Vertex.w (r.realize.solve.h.val ⟨e1,rfl⟩) = 1 := by
    rw [LocalSolution.solve_realize]
    exact (label ops ops Vertex.w).apply_symm_apply 1
  refine ⟨r.realize,value,fun h => ?_⟩
  have zero := (frozen_iff _ _).mp h left rfl (by simp)
  exact one_ne_zero (value.symm.trans ((congrArg (label ops ops Vertex.w) zero).trans
    (map_zero _)))

end SHIGURE.Ariadne.TwoStep
