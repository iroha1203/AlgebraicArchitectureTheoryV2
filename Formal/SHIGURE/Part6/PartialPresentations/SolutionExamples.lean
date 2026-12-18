import Formal.SHIGURE.Part6.PartialPresentations.SolutionQuantification
import Formal.SHIGURE.Part6.PartialPresentations.SlotSupport
import Formal.SHIGURE.Part6.PartialPresentations.PartialExamples

/-! # One shared slot and the quantifiers in (18.3)

## Implementation notes

Use actual completions with a recorded total and partial output. The
candidate is selected by reading the total operation in the structure.
Both validity and sufficiency therefore test the link to the record.
-/

namespace SHIGURE.Observation.SolutionExamples
open PartialExamples

/-- The two choices of the shared output in Definition 18.1. -/
def point (b : Bool) : ↥shared.Comp := ⟨_, equal_outputs_mem_shared b⟩

/-- A binary output on completions. -/
def output (w : ↥shared.Comp) : Bool := w.val.model.total () .empty

/-- The record determines the output from the named slot. -/
theorem output_eq (w : ↥shared.Comp) : output w = w.val.slot () :=
  (matches_total_iff _).mp ((mem_shared_iff _).mp w.property).1

/-- The positive sufficiency test for Theorem 18.12. -/
theorem all_sufficient : Sufficient output Set.univ := by
  apply (sufficient_iff _ _).mpr
  intro a b he
  exact (output_eq a).trans ((he () trivial).trans (output_eq b).symm)

/-- The negative test on the very same presentation and output. -/
theorem empty_insufficient : ¬ Sufficient output ∅ :=
  fun h => Bool.false_ne_true ((sufficient_iff _ _).mp h (point false) (point true)
    (fun _ hi => hi.elim))

/-- The second counterexample of Proposition 18.11 with candidates 0 and 1. -/
def varying : Problem shared (Fin 2) :=
  ⟨Set.univ, fun w c => c = if output w then 1 else 0⟩

/-- The solutions are respectively {0} and {1}. -/
theorem varying_solutions (w : ↥shared.Comp) :
    varying.solutions w = {if output w then 1 else 0} :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- Unique solutions at every completion need not agree. -/
theorem varying_example :
    varying.LocallyUnique ∧ ¬ varying.Global ∧ ¬ varying.CommonUnique := by
  have dis : ∀ c, varying.valid (point false) c → varying.valid (point true) c → False :=
    fun _ h k => (by decide : (0 : Fin 2) ≠ 1) (Eq.trans (Eq.symm h) k)
  refine ⟨fun _ => ⟨_, ⟨trivial, rfl⟩, fun _ h => h.2⟩, ?_, ?_⟩
  · intro h
    obtain ⟨c, hc, hv⟩ := varying.global_iff.mp h
    exact dis c ((hv _ c hc).mpr rfl) ((hv _ c hc).mpr rfl)
  · rintro ⟨c, ⟨_, hc⟩, _⟩
    exact dis c (hc _) (hc _)

/-- Restriction to a fixed singleton gives a positive example of G. -/
theorem fixed_global :
    (Problem.mk (P := shared) ({0} : Set (Fin 2)) (fun _ _ => True)).Global := by
  refine ⟨0, rfl, fun _ => Set.ext fun _ => ?_⟩
  exact ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- No candidate passes both a singleton bound and its exclusion. -/
theorem excluded :
    ¬ (Problem.mk (P := shared) ({0} : Set (Fin 2)) (fun _ c => c ≠ 0)).Everywhere := by
  intro h
  obtain ⟨_, hm, hn⟩ := h (point false)
  exact hn hm

end SHIGURE.Observation.SolutionExamples
