import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramRecordEquivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramStrictificationExamples

/-! # Evaluation of the strict square in Example 8.13

The subset V = {false} distinguishes the two prescribed identifications.
The original cyclic comparison survives the equivalence.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits
attribute [local instance] strictExpandedDiagramRecordsGroupoid

namespace EvaluatedDiagramStrictificationExamples

/-- The evaluation condition accepts the original false point of the fixed square. -/
def onlyFalse : Set Bool := {false}

/-- The identity-identified original square supplies an actual V-conditioned strict object with its original witness. -/
def plainAllowed :
    EvaluatedFiber ((IsStrictExpandedDiagram inclusion fixedSquare squareRecords).ι ⋙
      expandedDiagramEvaluation inclusion fixedSquare squareRecords identificationEvaluation) onlyFalse :=
  ⟨⟨plain, plain_strict⟩, ⟨⟨false, rfl⟩⟩, Iso.refl _⟩

/-- Changing only the fixed α to the original flip violates the actual V condition on the same record and square. -/
theorem twisted_not_allowed :
    ¬ ∃ x : EvaluatedFiber (expandedDiagramEvaluation inclusion fixedSquare squareRecords identificationEvaluation) onlyFalse,
      x.fst = twisted := by
  rintro ⟨x, same⟩
  have value : ((expandedDiagramEvaluation inclusion fixedSquare squareRecords identificationEvaluation).obj x.fst).as =
      x.snd.as.val :=
    Discrete.eq_of_hom
      (X := (expandedDiagramEvaluation inclusion fixedSquare squareRecords identificationEvaluation).obj x.fst)
      (Y := Discrete.mk x.snd.as.val) x.iso.hom
  rw [same] at value
  have marked : x.snd.as.val = false := x.snd.as.property
  exact Bool.noConfusion ((twisted_evaluation.symm.trans value).trans marked)

/-- The actual constructed equivalence takes that strict square back to its independent original record solution. -/
def originalAllowed : EvaluatedFiber identificationEvaluation onlyFalse :=
  (originalEvaluatedDiagramStrictificationEquivalence inclusion fixedSquare squareRecords inclusion_injective
    identificationEvaluation onlyFalse).functor.obj plainAllowed

/-- The actual original solution has exactly the same allowed value and membership witness. -/
theorem originalAllowed_value : originalAllowed.snd.as.val = false := rfl

/-- The original cyclic witness supplies a real evaluated comparison of the strict square. -/
def allowedWitnessLoop : plainAllowed ⟶ plainAllowed :=
  ⟨ObjectProperty.homMk witnessLoop, 𝟙 _, Subsingleton.elim _ _⟩

/-- The evaluated equivalence keeps the original nontrivial record loop, rather than replacing comparisons by propositions. -/
theorem originalAllowed_loop_nonidentity :
    (originalEvaluatedDiagramStrictificationEquivalence inclusion fixedSquare squareRecords inclusion_injective
      identificationEvaluation onlyFalse).functor.map allowedWitnessLoop ≠ 𝟙 originalAllowed := by
  intro same
  have value := congrArg (fun f : originalAllowed ⟶ originalAllowed => Multiplicative.toAdd f.fst.fst) same
  change (1 : ZMod 2) = 0 at value
  exact one_ne_zero value

end EvaluatedDiagramStrictificationExamples
end SHIGURE.ConstrainedChanges
