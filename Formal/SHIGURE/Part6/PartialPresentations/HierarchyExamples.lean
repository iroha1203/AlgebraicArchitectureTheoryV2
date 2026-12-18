import Formal.SHIGURE.Part6.PartialPresentations.SolutionExamples
import Formal.SHIGURE.Part6.PartialPresentations.SolutionHierarchy

/-! # Separating the four conditions of Proposition 18.11

## Implementation notes

The examples use the two values of the recorded output on `shared`. Computing
the intersection over all completions accounts for every realization of
either output, without replacing the completion type by a Boolean index.
-/

namespace SHIGURE.Observation
namespace SolutionExamples

open PartialExamples

/-- Proposition 18.11 example API. Both outputs occur, so the intersection of
solution sets indexed by the output is exactly the intersection of the two cases. -/
theorem iInter_output {Y : Type*} (S : Bool → Set Y) :
    (⋂ w : ↥shared.Comp, S (output w)) = S false ∩ S true := by
  ext c
  rw [Set.mem_iInter, Set.mem_inter_iff]
  refine ⟨fun h => ⟨h (point false), h (point true)⟩, fun h w => ?_⟩
  cases output w
  · exact h.1
  · exact h.2

/-- First counterexample of Proposition 18.11. Both candidates are always valid. -/
def twoChoices : Problem shared (Fin 2) := ⟨{0, 1}, fun _ _ => True⟩

/-- First counterexample of Proposition 18.11, including every completion. -/
theorem twoChoices_solutions (w : ↥shared.Comp) : twoChoices.solutions w = {0, 1} :=
  Set.ext fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- The first counterexample retains both solutions in the intersection. -/
theorem twoChoices_common : (⋂ w, twoChoices.solutions w) = {0, 1} := by
  letI : Nonempty ↥shared.Comp := ⟨point false⟩
  simp only [twoChoices_solutions, Set.iInter_const]

/-- First counterexample of Proposition 18.11, refuting E implies U. -/
theorem twoChoices_example : twoChoices.Everywhere ∧ ¬ twoChoices.LocallyUnique := by
  refine ⟨fun w => ⟨0, by rw [twoChoices_solutions]; exact Or.inl rfl⟩, fun hu => ?_⟩
  have h := hu (point false)
  rw [twoChoices_solutions] at h
  exact (by decide : (0 : Fin 2) ≠ 1) (h.unique (Or.inl rfl) (Or.inr rfl))

/-- The second counterexample of Proposition 18.11 has empty intersection. -/
theorem varying_common : (⋂ w, varying.solutions w) = ∅ := by
  simp only [varying_solutions]
  rw [iInter_output (fun b => {if b then (1 : Fin 2) else 0})]
  ext c
  simp

/-- Third counterexample of Proposition 18.11. Zero is valid alongside the
positive candidate selected by the recorded total output. -/
def overlap : Problem shared (Fin 3) :=
  ⟨Set.univ, fun w c => c = 0 ∨ c = if output w then 2 else 1⟩

/-- Third counterexample of Proposition 18.11, with fibers {0,1} and {0,2}. -/
theorem overlap_solutions (w : ↥shared.Comp) :
    overlap.solutions w = {0, if output w then 2 else 1} :=
  Set.ext fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩

/-- The third counterexample of Proposition 18.11 has precisely one common solution. -/
theorem overlap_common : (⋂ w, overlap.solutions w) = {0} := by
  simp only [overlap_solutions]
  rw [iInter_output (fun b => {(0 : Fin 3), if b then 2 else 1})]
  ext c
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert c
  decide

/-- Third counterexample of Proposition 18.11, refuting Q implies U. -/
theorem overlap_example : overlap.CommonUnique ∧ ¬ overlap.LocallyUnique := by
  refine ⟨(overlap.commonUnique_iff_iInter_eq_singleton ⟨_, (point false).property⟩).mpr
    ⟨0, overlap_common⟩, fun hu => ?_⟩
  have h := hu (point false)
  rw [overlap_solutions] at h
  exact (by decide : (0 : Fin 3) ≠ 1) (h.unique (Or.inl rfl) (Or.inr rfl))

end SolutionExamples
end SHIGURE.Observation
