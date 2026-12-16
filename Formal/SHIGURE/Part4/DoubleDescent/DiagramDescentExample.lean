import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramStrictificationExamples

/-! # The noninvertible edge of the Chapter 8 parallel pair under descent -/

noncomputable section
namespace SHIGURE.DiagramDescent.Example
open CategoryTheory CategoryTheory.Limits ConstrainedChanges
open DiagramStrictificationExamples
universe u v w t i j k l
variable {B : Type w} [Category.{t} B] (R : Type ⥤ B) [R.IsEquivalence]

/-- Restriction retains the noninvertible collapse even when only the two
vertices are fixed. All comparisons of this completion groupoid descend. -/
theorem nonfull :
    let Q := diagramCompletionPostcompose nonfullInclusion
      (nonfullInclusion ⋙ ordinaryDiagram) R
    Q.IsEquivalence ∧ ¬ nonfullInclusion.Full ∧
      ¬ IsIso ((Q.obj nonfullCompletion).fst.of.map WalkingParallelPairHom.left) := by
  refine ⟨completion _ _ _, nonfullInclusion_not_full, fun h => ?_⟩
  change IsIso (R.map (ordinaryDiagram.map WalkingParallelPairHom.left)) at h
  exact ordinaryDiagram_left_not_isIso (isIso_of_reflects_iso _ R)

/-- The equivalence still applies to the collision example where no
strict replacement exists. -/
theorem collision :
    (diagramCompletionPostcompose collapsedInclusion collidingFixed
      (𝟭 _)).IsEquivalence ∧
    IsEmpty (StrictDiagramCompletion collapsedInclusion collidingFixed) :=
  ⟨completion _ _ _, collidingFixed_strict_isEmpty⟩

end SHIGURE.DiagramDescent.Example
