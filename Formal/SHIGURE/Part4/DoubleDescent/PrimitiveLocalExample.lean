import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalData
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramStrictificationExamples

/-! # Separate failures of the equations and the identifications in Definition 10.7 -/

noncomputable section
namespace SHIGURE.PrimitiveLocal.Example
open CategoryTheory CategoryTheory.Limits ConstrainedChanges.DiagramStrictificationExamples
universe u v w t i j

/-- All parallel paths agree and all arrows are identifications. -/
def tests : Tests WalkingParallelPair where
  equation _ _ := True
  identification _ := True

/-- The test ignores vertex properties so both failures below are failures on edges. -/
abbrev check := accepts tests (fun _ (_ : Type) => True)

/-- The constant diagram with identity action passes both tests. -/
theorem positive : check ⟨(Functor.const WalkingParallelPair).obj Bool⟩ := by
  refine ⟨fun _ => trivial, fun _ _ _ => rfl, fun {x y} f _ => ?_⟩
  change IsIso (𝟙 Bool)
  infer_instance

/-- Even a pair of isomorphisms can fail the path equation. -/
theorem unequal :
    ¬ check ⟨parallelPair (𝟙 Bool) (Equiv.toIso (Equiv.swap true false)).hom⟩ := by
  intro h
  have eq := h.2.1 WalkingParallelPairHom.left WalkingParallelPairHom.right trivial
  have bad : true = false := congrArg (fun f => f true) eq
  exact Bool.noConfusion bad

/-- Repeating the same collapse satisfies the parallel equation but cannot
meet the demand that the left edge be an identification. -/
theorem collapse :
    let f := ordinaryDiagram.map WalkingParallelPairHom.left
    (parallelPair f f).map WalkingParallelPairHom.left =
      (parallelPair f f).map WalkingParallelPairHom.right ∧ ¬ check ⟨parallelPair f f⟩ := by
  exact ⟨rfl, fun h => ordinaryDiagram_left_not_isIso (h.2.2 WalkingParallelPairHom.left trivial)⟩

end SHIGURE.PrimitiveLocal.Example
