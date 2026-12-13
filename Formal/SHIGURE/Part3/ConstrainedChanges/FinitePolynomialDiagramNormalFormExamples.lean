import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramNormalForms
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples

/-! # Whole assembly of a quadratic diagram

For Theorem 8.6, evaluation recovers the quadratic candidate. Doubling the
state instead violates the quadratic quantity and prevents assembly.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

namespace WholeDiagramNormalFormExamples

open GeneralQuadraticExamples

/-- The original quadratic diagram is recovered by actual Hpoly arithmetic
and finite whole assembly, including its original nonempty extra/unit locus. -/
theorem quadratic_whole_quote :
    (wholeDiagramEvaluation quadraticSpec).obj
      (wholeDiagramSyntaxObject quadraticSpec quadraticCandidate) = quadraticSemantic := by
  exact wholeDiagramSyntaxObject_toCandidate quadraticSpec quadraticSemantic

/-- The genuine final assembly domain has the original quadratic candidate
as a positive instance, with every required component present. -/
theorem quadratic_assembly_defined :
    DiagramAssemblyDefined quadraticSpec (diagramQuoteInputs quadraticSpec quadraticCandidate) :=
  diagramQuoteInputs_defined quadraticSpec quadraticCandidate

/-- The same original state-doubling counterexample is rejected by the
whole arithmetic grammar: its evaluated output must be an actual candidate. -/
theorem quadratic_badRaw_not_generated :
    ¬ ∃ e : RuleCandidate (wholeDiagramRules quadraticSpec ℤ) none,
      e.eval.data = badRaw := by
  rintro ⟨e, same⟩
  exact badRaw_not_candidate ⟨e.eval, same⟩

/-- The original state-doubling tuple supplies the matrix slots of assembly;
its full vertex records, parameters and inverse entries are the original
quadratic candidate's inputs. -/
def quadraticBadAssemblyInputs :
    (s : DiagramAssemblySlot quadraticSpec) →
      diagramRuleData quadraticSpec ℤ (diagramAssemblyType quadraticSpec s)
  | .inl v => diagramQuoteInputs quadraticSpec quadraticCandidate (.inl v)
  | .inr (.inl ⟨e, s, i, j⟩) => badRaw.matrices e s i j
  | .inr (.inr s) => diagramQuoteInputs quadraticSpec quadraticCandidate (.inr (.inr s))

/-- Assembly reads the same original raw state-doubling data, before any
full domain condition is imposed on the supplied inputs. -/
theorem quadratic_bad_assembly_raw :
    diagramAssemblyRaw quadraticSpec quadraticBadAssemblyInputs = badRaw := by
  apply PolynomialDiagramSpec.RawData.ext
  · have coefficients := congrArg (fun d : quadraticSpec.RawData ℤ => d.coefficients)
      (diagramAssemblyRaw_quoteInputs quadraticSpec quadraticCandidate)
    exact coefficients
  · rfl
  · rfl

/-- The original nonlinear quantity obstruction rejects the actual full
assembly domain on these inputs, rather than only excluding a syntax image. -/
theorem quadratic_bad_assembly_not_defined :
    ¬ DiagramAssemblyDefined quadraticSpec quadraticBadAssemblyInputs := by
  intro defined
  exact badRaw_not_candidate
    ⟨diagramAssemblyCandidate quadraticSpec quadraticBadAssemblyInputs defined,
      quadratic_bad_assembly_raw⟩

end WholeDiagramNormalFormExamples
end SHIGURE.ConstrainedChanges
