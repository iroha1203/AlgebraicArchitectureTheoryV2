import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAssembleWords
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidate

/-! # Partial assembly for a family of typed local expressions

## Implementation notes

The arithmetic expressions on different charts have different
scalar rings. The outer rule for each translation takes the
family of bounded input expressions and the framed transition
data as parameter. There is no global finiteness requirement on
the cover, and no recorded object among the rule parameters.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)

/-- Definition 8.1. One outer assembly operation for each
translation. Its local expression trees use the finite arities
of the original polynomial rules on each chart. -/
def framedAssemblyShape (I : Type u) : RuleShape.{u} where
  TypeName := PUnit
  outputType := PUnit.unit
  Rule := I
  arity _ := 0
  inputType _ j := Fin.elim0 j
  resultType _ := PUnit.unit

/-- Definition 8.5. The local expressions have individual values.
The outer operation is partial on their chart and overlap equations. -/
abbrev framedAssemblyRules : RuleData (framedAssemblyShape I) where
  Data _ := Σ i, RecordedCandidate decl i
  Parameter i := BoundedWords (P i) T
  domain i := {x | AssemblyChecks (decl i) (wordEntries x.1)}
  interpret i x := ⟨i, assembleWords (decl i) ⟨x.val.1, x.property⟩⟩

/-- Theorem 8.6. The quoted local expressions generate the
original complete candidate at its own translation index. -/
def framedAssemblyCandidate (X : Σ i, RecordedCandidate decl i) :
    RuleCandidate (framedAssemblyRules decl) (framedAssemblyShape I).outputType :=
  let w := checkedQuote (decl X.1) X.2
  ⟨.app X.1 w.val (fun j => Fin.elim0 j), _, RuleEvaluates.app (R := framedAssemblyRules decl)
    X.1 w.val (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) w.property⟩

/-- Theorem 8.6. Evaluation is a left inverse of this generation,
including all original overlap, mark and inverse records. -/
theorem framedAssemblyCandidate_eval (X : Σ i, RecordedCandidate decl i) :
    (framedAssemblyCandidate decl X).eval = X := by
  obtain ⟨i, Y⟩ := X
  let w := checkedQuote (decl i) Y
  have e : (framedAssemblyCandidate decl ⟨i, Y⟩).eval =
      (⟨i, assembleWords (decl i) w⟩ : Σ j, RecordedCandidate decl j) :=
    (RuleCandidate.eval_eq_iff _ _).mpr (RuleEvaluates.app (R := framedAssemblyRules decl)
      i w.val (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) w.property)
  exact e.trans (congrArg (Sigma.mk i) (assembleWords_quote (decl i) Y))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
