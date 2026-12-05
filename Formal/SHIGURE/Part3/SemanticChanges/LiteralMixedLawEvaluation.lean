import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedTranslatedEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPreservationLaws

/-! # Reading generated preservation equations on all original inputs

The source primitive's actual graph supplies its known value. Equality of
the two mixed terms then tests exactly the original translated target graph,
without reflecting H or requiring an undefined source partial value.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

/-- Law-evaluation helper: a known source value reduces positive term equality using functionality of term evaluation. -/
private theorem termEq_iff_of_evaluates {S : Signature.{u}} {Γ : List S.SortType} {s : S.SortType}
    (t u : Term S Γ s) (C : Structure S) (xs : Assignment C.carrier Γ) (y : C.carrier s)
    (known : t.Evaluates C xs y) :
    (Formula.termEq t u).Holds C xs ↔ u.Evaluates C xs y := by
  rw [Formula.holds_termEq]
  constructor
  · rintro ⟨z, left, right⟩
    have same : y = z := t.evaluates_unique C xs known ((t.mem_eval_iff C xs z).mp left)
    subst z
    exact (u.mem_eval_iff C xs y).mp right
  · intro right
    exact ⟨y, (t.mem_eval_iff C xs y).mpr known, (u.mem_eval_iff C xs y).mpr right⟩

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- All mixed Law inputs are exactly the independently supplied original source input tuples. -/
theorem law_holds_iff_original_inputs (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (Γ : List P.theory.signature.SortType)
    (input conclusion : Formula (signature P Q f) (Γ.map (leftSort P Q))) :
    (Law.mk (Γ.map (leftSort P Q)) input conclusion).Holds (assembleStructure f D A B H) ↔
      ∀ xs : Assignment A.model.obj.carrier Γ,
        input.Holds (assembleStructure f D A B H)
          (writeAssignment (leftSort P Q) (left_carrier D A B) xs) →
        conclusion.Holds (assembleStructure f D A B H)
          (writeAssignment (leftSort P Q) (left_carrier D A B) xs) := by
  constructor
  · intro holds xs input
    exact holds _ input
  · intro holds e input
    obtain ⟨xs, same⟩ := (assignmentEquiv (leftSort P Q) (left_carrier D A B) Γ).symm.surjective e
    change writeAssignment (leftSort P Q) (left_carrier D A B) xs = e at same
    subst e
    exact holds xs input

/-- The actual generated source-domain formula retains exactly the original domain subset. -/
theorem sourceDomainFormula_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (p : P.theory.signature.Partial)
    (xs : Assignment A.model.obj.carrier (P.theory.signature.partialArity p).inputs) :
    (sourceDomainFormula f p).Holds (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs) ↔ xs ∈ A.model.obj.partialDomain p := by
  simpa only [Formula.holds_atom, Atomic.holds_domain, Assignment.pull_id] using
    sourceFormula_holds_iff f D A B H (.atom (.domain p (fun v => v))) xs

/-- The generated source-relation formula tests the whole original relation. -/
theorem sourceRelationFormula_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (r : P.theory.signature.Rel) (xs : Assignment A.model.obj.carrier (P.theory.signature.relInputs r)) :
    (sourceRelationFormula f r).Holds (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs) ↔ xs ∈ A.model.obj.relation r := by
  simpa only [Formula.holds_atom, Atomic.holds_rel, Assignment.pull_id] using
    sourceFormula_holds_iff f D A B H (.atom (.rel r (fun v => v))) xs

/-- At each original source-graph value, the actual generated equation is precisely the primitive target condition. -/
theorem operationEquation_holds_iff (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (i : Interpretation P.theory Q.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom f)
    (op : Operation P.theory.signature) (xs : Assignment A.model.obj.carrier op.arity.inputs)
    (y : A.model.obj.carrier op.arity.output) (known : A.model.obj.Graph op xs y) :
    (Formula.termEq (applyH f op.arity.output (sourceOperationTerm f op))
      (targetOperationTermFor f i same op)).Holds (assembleStructure f D A B H)
      (writeAssignment (leftSort P Q) (left_carrier D A B) xs) ↔
        (i.translation.operation op).Evaluates B.model.obj
          ((xs.map (completeHFor f D A B H i same)).mapSorts i.onSort)
          (completeHFor f D A B H i same op.arity.output y) := by
  have source := (sourceOperation_evaluates_iff f D A B H op xs y).mpr known
  have lhs := applyH_evaluates f D A B H op.arity.output (sourceOperationTerm f op) _ y source
  exact (termEq_iff_of_evaluates _ _ _ _ _ lhs).trans
    (targetOperationTermFor_evaluates_iff f D A B H i same op xs y)

end SHIGURE.SemanticChanges.LiteralMixed
