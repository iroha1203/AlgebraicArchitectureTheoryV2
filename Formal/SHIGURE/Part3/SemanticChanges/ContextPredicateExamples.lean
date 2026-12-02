import Formal.SHIGURE.Part3.SemanticChanges.RestrictedLawLeafExample

/-! # Contexts that distinguish two names of the same Law

In the one-sort presentation of `RestrictedLawLeafExample`, both L₀ and L₁
declare the closed sequent ⊤ ⊢ ⊤. Keep L₀ and vary the required leaf used by
the representative. Then keep that representative and vary the retention
of the shared sort to test the extra condition on comparison contexts.
-/

open CategoryTheory

noncomputable section

namespace SHIGURE.SemanticChanges.ContextPredicateExamples

open RestrictedLawLeafExample

/-- Neither side of the closed sequent mentions any declaration. -/
private theorem statement_support : Declaration.lawBody (P := presentation) statement = ∅ := by
  simp [Declaration.lawBody_eq, statement, Declaration.sorts_eq_image, Declaration.formula_truth]

/-- Retain just L₀ among the Laws, and the indicated subset of the single sort. -/
def context (sorts : Set Unit) : DeclarationContext presentation where
  declarations
    | .sort s => s ∈ sorts
    | .law n => n = Label.L₀
    | _ => False
  closed := by
    intro d _
    cases d with
    | sort s => exact Set.empty_subset _
    | law n =>
      rw [Declaration.nonderived_dependencies_of_no_coefficient n (by intro e; cases e) rfl]
      rw [show presentation.laws.statement n = statement from rfl, statement_support]
      exact Set.empty_subset _
    | total f => exact nomatch f
    | relation r => exact nomatch r
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q

/-- The original preservation tree adds exactly its chosen required Law to the closed sequent. -/
private theorem chosen_support (n : Label) (sourceName : presentation.theory.LawName) :
    Declaration.derivation (P := presentation) ((representative n).preserves sourceName) =
      {Declaration.law n} := by
  change Declaration.lawBody (P := presentation) statement ∪ {Declaration.law n} = _
  rw [statement_support, Set.empty_union]

/-- The actual L₀ leaf survives in the L₀ context for either choice of retained sorts. -/
theorem pair_keeps_selected_leaf (sorts : Set Unit) :
    IsTranslationContextPair (representative .L₀) (context sorts) (context sorts) := by
  refine ⟨fun _ h => h, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    exact nomatch f
  · intro r
    exact nomatch r
  · intro p
    exact nomatch p
  · intro q
    exact nomatch q
  · intro name _
    rw [chosen_support]
    apply Set.singleton_subset_iff.mpr
    rfl

/-- For the very same source Law and contexts, choosing the L₁ leaf fails. -/
theorem pair_rejects_omitted_leaf (sorts : Set Unit) :
    ¬ IsTranslationContextPair (representative .L₁) (context sorts) (context sorts) := by
  intro pair
  have supported := pair.2.2.2.2.2 (⟨Label.L₀, rfl⟩ : presentation.theory.LawName) rfl
  rw [chosen_support] at supported
  have impossible : Label.L₁ = Label.L₀ := supported (Set.mem_singleton _)
  cases impossible

/-- This signature has no total, partial or quantity operations. -/
private theorem no_operation (op : Operation signature) : False := by
  cases op with
  | total f => exact nomatch f
  | partialOp p => exact nomatch p
  | quantity q => exact nomatch q

/-- In the absence of nonlogical primitives the identity and composition witnesses
have just their specified agreement on sorts. The Law leaf remains part of the representative. -/
private def comparisonWitness (left right : Interpretation presentation.theory presentation.theory)
    (sortEq : left.onSort = right.onSort) : InterpretationWitness (P := presentation)
      (Q := presentation) left right where
  sortEq := sortEq
  operation op := (no_operation op).elim
  relation r := nomatch r
  domain p := nomatch p

/-- Every arrow in the one-object discrete category uses the representative with leaf `n`.
The shared subsignature consists of the unique sort. -/
def family (n : Label) : TheoryPresentationData (Discrete Unit) where
  presentation _ := presentation
  representative _ := representative n
  fixedSignature := signature
  fixedNames _ := ⟨SignatureNames.identity signature,
    Function.injective_id, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id⟩
  fixedSorts _ _ := rfl
  identityWitness _ := comparisonWitness _ _ rfl
  compositionWitness _ _ := comparisonWitness _ _ rfl

/-- Unit and composition comparisons retain the chosen sorts; neither uses a Law leaf. -/
private theorem witness_support {left right : Interpretation presentation.theory presentation.theory}
    (w : InterpretationWitness (P := presentation) (Q := presentation) left right)
    (onSort : ∀ s, right.onSort s = s) (sorts : Set Unit) (d : Declaration presentation)
    (retained : d ∈ (context sorts).declarations) :
    w.support d ⊆ (context sorts).declarations := by
  cases d with
  | sort s =>
    change {Declaration.sort (right.onSort s)} ⊆ (context sorts).declarations
    rw [onSort s]
    exact Set.singleton_subset_iff.mpr retained
  | law _ => exact Set.empty_subset _
  | total f => exact nomatch f
  | relation r => exact nomatch r
  | partialOp p => exact nomatch p
  | quantity q => exact nomatch q

/-- The L₀ representative and both arrow comparisons respect the chosen context. -/
theorem family_keeps_selected_leaf (sorts : Set Unit) :
    (family .L₀).IsContextFamily (fun _ => context sorts) := by
  refine ⟨fun _ => pair_keeps_selected_leaf sorts, ?_, ?_⟩
  · intro i d retained
    exact witness_support ((family .L₀).identityWitness i) (fun _ => rfl) sorts d retained
  · intro i j k f g d retained
    exact witness_support ((family .L₀).compositionWitness f g) (fun _ => rfl) sorts d retained

/-- On the same context, the identity arrow alone detects the omitted L₁ leaf. -/
theorem family_rejects_omitted_leaf (sorts : Set Unit) :
    ¬ (family .L₁).IsContextFamily (fun _ => context sorts) := by
  intro accepted
  exact pair_rejects_omitted_leaf sorts (accepted.1 (𝟙 (Discrete.mk ())))

/-- Adding the shared sort gives a comparison context while still omitting L₁. -/
theorem comparison_keeps_fixed_sort :
    (family .L₀).IsComparisonContextFamily (fun _ => context Set.univ) := by
  refine ⟨family_keeps_selected_leaf _, ?_⟩
  intro i d used
  rcases used with (((⟨s, rfl⟩ | ⟨f, rfl⟩) | ⟨r, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩
  · exact Set.mem_univ (s : Unit)
  · exact nomatch f
  · exact nomatch r
  · exact nomatch p
  · exact nomatch q

/-- With the same L₀ representative, retaining only L₀ still gives a basic family
but loses the fixed sort required by a comparison context. -/
theorem comparison_rejects_omitted_sort :
    ¬ (family .L₀).IsComparisonContextFamily (fun _ => context ∅) := by
  intro accepted
  have fixed : Declaration.sort () ∈ (family .L₀).fixedSupport (Discrete.mk ()) :=
    Or.inl (Or.inl (Or.inl (Or.inl ⟨(), rfl⟩)))
  exact accepted.2 (Discrete.mk ()) fixed

end SHIGURE.SemanticChanges.ContextPredicateExamples
end
