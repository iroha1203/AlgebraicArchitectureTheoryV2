import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedTranslatedSyntax
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointModels

/-! # Actual primitive preservation Laws for Construction 7.5

Every clause below is an existing positive Law AST. The partial-value clause
uses the source domain as its antecedent and compares the two value graphs
only there. The original endpoint Laws are retained as a separate summand.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

/-- The five primitive clause families; a partial quantity uses both partial clauses. -/
inductive PrimitiveLawIndex (S : Signature.{u})
  | total : S.Total → PrimitiveLawIndex S
  | relation : S.Rel → PrimitiveLawIndex S
  | partialDomain : S.Partial → PrimitiveLawIndex S
  | partialValue : S.Partial → PrimitiveLawIndex S
  | quantity : S.Quantity → PrimitiveLawIndex S

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The actual source-domain atom, renamed into the original mixed input positions. -/
def sourceDomainFormula (f : P ⟶ Q) (p : P.theory.signature.Partial) :
    Formula (signature P Q f) ((P.theory.signature.partialArity p).inputs.map (leftSort P Q)) :=
  (leftNames P Q f).val.formula (.atom (.domain p (fun v => v)))

/-- The actual source relation at its original complete input context. -/
def sourceRelationFormula (f : P ⟶ Q) (r : P.theory.signature.Rel) :
    Formula (signature P Q f) ((P.theory.signature.relInputs r).map (leftSort P Q)) :=
  (leftNames P Q f).val.formula (.atom (.rel r (fun v => v)))

/-- Each primitive declaration generates its displayed positive preservation Law. -/
def preservationLawFor (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) :
    PrimitiveLawIndex P.theory.signature → Law (signature P Q f)
  | .total n =>
      ⟨(P.theory.signature.totalArity n).inputs.map (leftSort P Q), .truth,
        .termEq (applyH f (P.theory.signature.totalArity n).output (sourceOperationTerm f (.total n)))
          (targetOperationTermFor f i same (.total n))⟩
  | .relation r =>
      ⟨(P.theory.signature.relInputs r).map (leftSort P Q), sourceRelationFormula f r,
        targetFormulaFor f i same (P.theory.signature.relInputs r) (i.translation.relation r)⟩
  | .partialDomain p =>
      ⟨(P.theory.signature.partialArity p).inputs.map (leftSort P Q), sourceDomainFormula f p,
        targetFormulaFor f i same (P.theory.signature.partialArity p).inputs
          (i.translation.partialDomain p)⟩
  | .partialValue p =>
      ⟨(P.theory.signature.partialArity p).inputs.map (leftSort P Q), sourceDomainFormula f p,
        .termEq (applyH f (P.theory.signature.partialArity p).output (sourceOperationTerm f (.partialOp p)))
          (targetOperationTermFor f i same (.partialOp p))⟩
  | .quantity q =>
      ⟨(P.theory.signature.quantityArity q).inputs.map (leftSort P Q), .truth,
        .termEq (applyH f (P.theory.signature.quantityArity q).output (sourceOperationTerm f (.quantity q)))
          (targetOperationTermFor f i same (.quantity q))⟩

/-- Partial values are required only on the source domain, as in the fourth displayed clause. -/
theorem preservationLawFor_partialValue_input (f : P ⟶ Q)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (p : P.theory.signature.Partial) :
    (preservationLawFor f i same (.partialValue p)).input = sourceDomainFormula f p := rfl

/-- The domain-preservation clause has that same original source-domain antecedent. -/
theorem preservationLawFor_partialDomain_input (f : P ⟶ Q)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (p : P.theory.signature.Partial) :
    (preservationLawFor f i same (.partialDomain p)).input = sourceDomainFormula f p := rfl

/-- The actual comparison theory contains all original endpoint Laws and the generated preservation Laws. -/
def comparisonTheoryFor (P Q : ClosedFixedTheory K) (f : P ⟶ Q)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f) : Theory.{u} where
  signature := signature P Q f
  LawName := (endpointTheory P Q f).LawName ⊕ PrimitiveLawIndex P.theory.signature
  law
    | .inl l => (endpointTheory P Q f).law l
    | .inr l => preservationLawFor f i same l

/-- Every quotient arrow supplies an actual comparison theory without extra representative data in its objects. -/
def comparisonTheory (P Q : ClosedFixedTheory K) (f : P ⟶ Q) : Theory.{u} :=
  comparisonTheoryFor P Q f (representative f) (representative_eq f)

/-- All written comparison Laws hold exactly when both the endpoint and generated families hold. -/
theorem comparisonTheoryFor_holds_iff (f : P ⟶ Q) (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (C : Structure (signature P Q f)) :
    (comparisonTheoryFor P Q f i same).Holds C ↔
      (endpointTheory P Q f).Holds C ∧ ∀ l, (preservationLawFor f i same l).Holds C := by
  constructor
  · intro holds
    exact ⟨fun l => holds (.inl l), fun l => holds (.inr l)⟩
  · rintro ⟨endpoints, preserves⟩ (l | l)
    · exact endpoints l
    · exact preserves l

end SHIGURE.SemanticChanges.LiteralMixed
