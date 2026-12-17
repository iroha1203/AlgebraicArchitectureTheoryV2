import Formal.SHIGURE.Part4.Ariadne.CycleLocalData

/-! # The empty permission condition rejects a genuine local repair in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open Piece

/-- The translation by (1,0) on the outward edge solves the face equations
and is permitted at full scope but rejected at empty scope. -/
theorem permission_test (T : A ≃ₗ[F] A) :
    ∃ a : LocalRepair (diagram T) emptyPart (part false),
      permitted T Set.univ (part false) a ∧ ¬ permitted T ∅ (part false) a := by
  let r : LocalSolution (diagram T) emptyPart (part false) :=
    { h := ⟨fun d => (label (ops T) (ops T) d.val.2.1).symm (1,0),
        (mem_relative _ emptyPart.edges _).mpr fun _ h => h.elim⟩
      equation := funext fun i => i.val.elim }
  have hv : label (ops T) (ops T) Vertex.t (r.realize.solve.h.val ⟨e,rfl⟩) = (1,0) := by
    rw [LocalSolution.solve_realize]
    exact (label (ops T) (ops T) Vertex.t).apply_symm_apply _
  refine ⟨r.realize,fun _ h => (h trivial).elim,fun h => ?_⟩
  have hz := h ⟨e,rfl⟩ (by simp)
  rw [hz,map_zero] at hv
  exact zero_ne_one (congrArg Prod.fst hv : (0 : F) = 1)

end SHIGURE.Ariadne.RoundTrip
