import Formal.SHIGURE.Part3.SemanticChanges.DerivedFixedDeclarationContexts

/-! # A named Law used by a fixed comparison

An identity representative on a unary relation uses reflexivity for its unit
and composition comparisons. The forward fixed comparison uses the declared
Law from the relation to itself. Its backward comparison uses reflexivity.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.DerivedFixedContextPredicateExamples

noncomputable section

/-- The single sort carries one unary relation. -/
private def signature : Signature where
  SortType := Unit
  Total := Empty
  Rel := Unit
  Partial := Empty
  Quantity := Empty
  totalArity x := nomatch x
  relInputs _ := [()]
  partialArity x := nomatch x
  quantityArity x := nomatch x

/-- The unary relation on its declared variable. -/
private def atom : Formula signature [()] := namedRelation (S := signature) ()

/-- The only declared Law has the unary atom on both sides. -/
private def presentation : PrimitivePresentation where
  signature := signature
  laws := ⟨Unit, fun _ => ⟨[()], atom, atom⟩, fun _ => .required⟩
  derived _ h := nomatch h

/-- None of the three operation namespaces has a name. -/
private theorem no_operation (op : Operation signature) : False := by
  cases op with
  | total n => exact nomatch n
  | partialOp n => exact nomatch n
  | quantity n => exact nomatch n

/-- Every unary reindexing sends the unique input position to itself. -/
private theorem unary_atom (r : signature.Rel) (a : Renaming [()] [()]) :
    Formula.atom (Atomic.rel (sig := signature) r (@a)) = atom := by
  cases r
  apply congrArg (fun b : Renaming [()] [()] => Formula.atom (Atomic.rel (sig := signature) () (@b)))
  funext s x
  cases s
  cases x with
  | here =>
    cases a Var.here with
    | here => rfl
    | there y => exact nomatch y
  | there y => exact nomatch y

/-- All arrows use the actual identity interpretation. -/
private abbrev representative := Interpretation.identity presentation.theory

/-- The representative reads the single unary relation on its only variable. -/
private theorem identity_atom (r : signature.Rel) : representative.translation.relation r = atom :=
  unary_atom r _

/-- The double translation reads the same atom on the same variable. -/
private theorem composite_atom (r : signature.Rel) : (representative.comp representative).translation.relation r = atom :=
  unary_atom r _

/-- The chosen unit and composition proofs are reflexivity after identifying the written unary atoms. -/
private def ordinaryPair {p q : Formula signature [()]} (hp : p = atom) (hq : q = atom) :
    DerivationPair presentation p q := by
  subst p q
  exact ⟨.refl (T := presentation.theory) atom, .refl (T := presentation.theory) atom⟩

/-- Both ends of the unit proof use the identity interpretation. -/
private def unitWitness : InterpretationWitness (P := presentation) (Q := presentation) representative representative where
  sortEq := rfl
  operation op := (no_operation op).elim
  relation r := ordinaryPair (identity_atom r) (identity_atom r)
  domain p := nomatch p

/-- The composite and the designated representative induce the same written atom. -/
private def compWitness : InterpretationWitness (P := presentation) (Q := presentation)
    representative (representative.comp representative) where
  sortEq := rfl
  operation op := (no_operation op).elim
  relation r := ordinaryPair (identity_atom r) (composite_atom r)
  domain p := nomatch p

/-- A one-object indexed family fixing its unary relation and its sort. -/
def family : TheoryPresentationData (Discrete Unit) where
  presentation _ := presentation
  representative _ := representative
  fixedSignature := signature
  fixedNames _ := ⟨SignatureNames.identity signature,
    Function.injective_id, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id⟩
  fixedSorts _ _ := rfl
  identityWitness _ := unitWitness
  compositionWitness _ _ := compWitness

/-- The comparison uses the named Law in the forward direction and reflexivity in the backward direction. -/
private def fixedPair {p q : Formula signature [()]} (hp : p = atom) (hq : q = atom) :
    DerivationPair presentation p q := by
  subst p q
  exact ⟨.required (T := presentation.theory) ⟨(), rfl⟩, .refl (T := presentation.theory) atom⟩

/-- The chosen fixed witness uses the named Law for the retained relation. -/
def witness : family.DerivedFixedRepresentatives := fun _ =>
  { sorts := fun _ => rfl
    operation := fun op => (no_operation op).elim
    relation := fun r =>
      { contextEq := rfl
        trees := fixedPair (identity_atom r) (unary_atom r _) }
    domain := fun p => nomatch p }

/-- The smaller context retains the sort and relation, omitting the Law. -/
private def language : DeclarationContext presentation where
  declarations
    | .sort _ | .relation _ => True
    | _ => False
  closed := by
    intro d h
    cases d with
    | sort _ => exact Set.empty_subset _
    | relation r =>
      rw [Declaration.relation_dependencies]
      rintro _ ⟨s, _, rfl⟩
      trivial
    | law _ => exact h.elim
    | total f => exact nomatch f
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q

/-- The smaller language supports the chosen translation on every retained declaration. -/
private theorem translation_supported : IsTranslationContextPair representative language language := by
  refine ⟨fun _ _ => True.intro, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    exact nomatch f
  · intro r _
    rw [identity_atom]
    change {Declaration.relation ()} ⊆ language.declarations
    exact Set.singleton_subset_iff.mpr True.intro
  · intro p
    exact nomatch p
  · intro q
    exact nomatch q
  · intro _ notKept
    exact notKept.elim

/-- Reflexivity at the unary atom uses only its variable sort and its relation name. -/
private theorem ordinary_supported {p q : Formula signature [()]} (hp : p = atom) (hq : q = atom) :
    (ordinaryPair hp hq).support ⊆ language.declarations := by
  subst p q
  have one : Declaration.derivation (Derivation.refl (T := presentation.theory) atom) ⊆ language.declarations := by
    change ((Declaration.sorts (P := presentation) [()] ∪ {Declaration.relation ()}) ∪ {Declaration.relation ()}) ∪ ∅ ⊆ language.declarations
    have sorts : Declaration.sorts [()] ⊆ language.declarations := by
      rintro _ ⟨s, _, rfl⟩
      trivial
    have rel : {Declaration.relation ()} ⊆ language.declarations := Set.singleton_subset_iff.mpr True.intro
    exact Set.union_subset (Set.union_subset (Set.union_subset sorts rel) rel) (Set.empty_subset _)
  exact Set.union_subset one one

/-- Sorts, the unary relation and empty Law support exhaust both ordinary comparisons. -/
private theorem comparison_supported {f g : Interpretation presentation.theory presentation.theory}
    (w : InterpretationWitness (P := presentation) (Q := presentation) f g)
    (relation : ∀ r, (w.relation r).support ⊆ language.declarations)
    (d : Declaration presentation) : w.support d ⊆ language.declarations := by
  cases d with
  | sort s => exact Set.singleton_subset_iff.mpr True.intro
  | relation r => exact relation r
  | law _ => exact Set.empty_subset _
  | total n => exact nomatch n
  | quantity n => exact nomatch n
  | partialOp n => exact nomatch n

/-- Keeping just the sort and relation supports the representative and both ordinary comparisons. -/
def basic : family.Ctx := ⟨fun _ => language, by
  refine ⟨fun _ => translation_supported, ?_, ?_⟩
  · intro _ d _
    exact comparison_supported unitWitness (fun r => ordinary_supported (identity_atom r) (identity_atom r)) d
  · intro _ _ _ _ _ d _
    exact comparison_supported compWitness (fun r => ordinary_supported (identity_atom r) (composite_atom r)) d⟩

/-- The smaller basic context keeps the tested generator and its free sort and omits its named Law. -/
theorem basic_keeps_relation_and_sort (i : Discrete Unit) :
    Declaration.relation () ∈ (basic.val i).declarations ∧ Declaration.sort () ∈ (basic.val i).declarations ∧
      Declaration.law () ∉ (basic.val i).declarations :=
  ⟨True.intro, True.intro, id⟩

/-- The full context supports these same chosen comparison trees. -/
theorem full_accepts_selected_law :
    ∃ U : family.SupportedFixedCtx witness, U.val = family.full :=
  ⟨family.fullSupportedFixed witness, rfl⟩

/-- The forward tree retains the Law name at every retyping of the unary atom. -/
private theorem forward_uses_law {p q : Formula signature [()]} (hp : p = atom) (hq : q = atom) :
    Declaration.law () ∈ (fixedPair hp hq).support := by
  subst p q
  exact Or.inl (Declaration.law_mem_derivationOf_required (P := presentation) (T := presentation.theory)
    rfl Subtype.val (⟨(), rfl⟩ : presentation.theory.LawName))

/-- These fixed comparison trees cannot extend the basic context that omits their required Law. -/
theorem basic_rejects_selected_law :
    ¬ ∃ U : family.SupportedFixedCtx witness, U.val = basic := by
  rintro ⟨⟨U, accepted⟩, eqn⟩
  change U = basic at eqn
  subst U
  let i := Discrete.mk ()
  have kept := accepted (𝟙 i) (.relation ()) True.intro
  exact (basic_keeps_relation_and_sort i).2.2
    (kept (forward_uses_law (identity_atom ()) (unary_atom () _)))

end
end SHIGURE.SemanticChanges.DerivedFixedContextPredicateExamples
