import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedRepresentatives
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNames
import Formal.SHIGURE.Part1.Substitution

/-! # Actual map terms and position-preserving mixed substitution

Construction 7.5 applies an added unary symbol at each nonfixed source sort.
At a fixed sort it uses only the result-sort cast of the original term.
The substitution keeps original variable positions even for repeated sorts
and noninjective quotient sort maps.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Retype a result sort without altering the term's input context. -/
def castResult {S : Signature.{u}} {Γ : List S.SortType} {s t : S.SortType}
    (same : s = t) (term : Term S Γ s) : Term S Γ t :=
  cast (congrArg (Term S Γ) same) term

/-- The result-sort cast transports precisely the original evaluated value. -/
theorem castResult_evaluates {S : Signature.{u}} {Γ : List S.SortType} {s t : S.SortType}
    (same : s = t) (term : Term S Γ s) (C : Structure S)
    (xs : Assignment C.carrier Γ) (y : C.carrier s) :
    (castResult same term).Evaluates C xs (cast (congrArg C.carrier same) y) ↔
      term.Evaluates C xs y := by
  cases same
  rfl

/-- A fixed source sort and its translated target sort are the same literal shared sort. -/
theorem fixed_sort_eq (f : P ⟶ Q) (s : P.theory.signature.SortType)
    (fixed : s ∈ Set.range P.names.val.onSort) :
    leftSort P Q s = rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s) := by
  obtain ⟨k, rfl⟩ := fixed
  rw [leftSort_fixed, ClosedFixedTheory.Hom.sortMap_fixed, rightSort_fixed]

/-- The actual H term uses an added total symbol only on the source-variable sorts. -/
def applyH (f : P ⟶ Q) {Γ : List (SortName P Q)}
    (s : P.theory.signature.SortType) (term : Term (signature P Q f) Γ (leftSort P Q s)) :
    Term (signature P Q f) Γ (rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s)) := by
  classical
  exact if fixed : s ∈ Set.range P.names.val.onSort then
    castResult (fixed_sort_eq f s fixed) term
  else
    Term.app (sig := signature P Q f) (.total (Sum.inr ⟨s, fixed⟩)) (Term.argsCons term Term.argsNil)

/-- Every source-variable term is acted on by its original added map symbol. -/
theorem applyH_variable (f : P ⟶ Q) {Γ : List (SortName P Q)} (s : VariableSort P)
    (term : Term (signature P Q f) Γ (leftSort P Q s.val)) :
    applyH f s.val term =
      Term.app (sig := signature P Q f) (.total (Sum.inr s)) (Term.argsCons term Term.argsNil) := by
  simp only [applyH, dif_neg s.property]

/-- At each fixed sort H is exactly the identity term with its declared result-sort cast. -/
theorem applyH_fixed (f : P ⟶ Q) {Γ : List (SortName P Q)} (k : K.SortType)
    (term : Term (signature P Q f) Γ (leftSort P Q (P.names.val.onSort k))) :
    applyH f (P.names.val.onSort k) term =
      castResult (fixed_sort_eq f _ (Set.mem_range_self k)) term := by
  simp only [applyH, dif_pos (Set.mem_range_self k)]

/-- The whole translated target input context is substituted by H at each original source position. -/
def hSubstitution (f : P ⟶ Q) (Γ : List P.theory.signature.SortType) :
    Substitution (signature P Q f)
      (Γ.map (fun s => rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s)))
      (Γ.map (leftSort P Q)) where
  get := Var.reindex (fun s => rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s))
    (fun {s} v => applyH f s (.var (v.mapSorts (leftSort P Q))))

/-- Every original variable position is replaced by exactly its own H term. -/
theorem hSubstitution_apply (f : P ⟶ Q) (Γ : List P.theory.signature.SortType)
    {s : P.theory.signature.SortType} (v : Var Γ s) :
    hSubstitution f Γ
        (v.mapSorts (fun s => rightSort P Q (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s))) =
      applyH f s (.var (v.mapSorts (leftSort P Q))) :=
  Var.reindex_mapSorts _ _ v

end SHIGURE.SemanticChanges.LiteralMixed
