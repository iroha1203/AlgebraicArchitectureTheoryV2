import Formal.SHIGURE.Part6.OverwritePareto.Plans.Input
import Formal.SHIGURE.Part6.OverwritePareto.Plans.PhysicalField

/-! # Running the field procedure on Example 21.29

## Implementation notes

The only permitted question reads the one coordinate of the input.
One designation in this example requires that question, and the
other can be solved with none. The decision here concerns the
generated decoder itself, using the same two-edge network.
-/

namespace SHIGURE.Ariadne.Overwrite.FiniteParallel

open Quiver Network Primitives SHIGURE.Overwrite.Pareto
open scoped SHIGURE.Ariadne.Overwrite
open Correction.Effective Query Query.Decision Matrix

/-- All labels of the single-question table. -/
theorem covers : ∀ j : Fin 1, j ∈ [0] := by decide

variable (R : Type*) [Field R] [DecidableEq R]

/-- The solver with an identity reading and the two designations. -/
def runField :=
  (data R).fieldWrites designated key rows (line R) (1 : Smith.Mat R 1 1) [0] covers
    (fun _ => inferInstance)

/-- With the first edge alone, a schedule works exactly if it asks
the permitted question at least once. -/
theorem field_first (js : List (Fin 1)) :
    (∃ d, runField R false js = some d) ↔ 0 ∈ js := by
  have h := (data R).fieldWrites_spec designated key rows (line R)
    (1 : Smith.Mat R 1 1) [0] covers (fun _ => inferInstance)
  refine (h.some_iff false js).trans ((needs_input R _).trans ?_)
  constructor
  · intro inj
    by_contra hn
    let x : domain (line R) := ⟨0, line_mem R 0⟩
    let y : domain (line R) := ⟨1, line_mem R 1⟩
    have e : x = y := inj (observe_eq_iff.mpr fun j hj => by
      have hj' := List.mem_toFinset.mp hj
      rw [Subsingleton.elim j 0] at hj'
      exact (hn hj').elim)
    exact zero_ne_one (congrArg (fun v : domain (line R) => v.val 0) e)
  · intro hj x y he
    have h₀ := observe_eq_iff.mp he 0 (List.mem_toFinset.mpr hj)
    rw [Correction.ask, Correction.ask, probes_apply, probes_apply, one_mulVec, one_mulVec] at h₀
    apply Subtype.ext
    ext i
    rwa [Subsingleton.elim i 0]

/-- When both edges are written the generated solver accepts an
empty list, independently of the unknown input. -/
theorem field_both : ∃ d, runField R true [] = some d :=
  (((data R).fieldWrites_spec designated key rows (line R)
    (1 : Smith.Mat R 1 1) [0] covers (fun _ => inferInstance)).some_iff true []).mpr
      (common_zero R _)

end SHIGURE.Ariadne.Overwrite.FiniteParallel
