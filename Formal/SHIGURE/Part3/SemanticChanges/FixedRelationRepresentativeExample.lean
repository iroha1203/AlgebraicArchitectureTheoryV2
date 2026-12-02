import Formal.SHIGURE.Part3.SemanticChanges.DerivedFixedContextEvaluation

/-! # A nonliteral representative of the identity fixing a unary relation

The only arrow in the indexing category is represented by sending the fixed
relation to its conjunction with itself. The two-way unit, composition and
fixed comparison trees use only the relation and its sort.
-/

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace SHIGURE.SemanticChanges.FixedRelationRepresentativeExample

/-- One sort, one fixed unary relation and no operations. -/
def signature : Signature where
  SortType := Unit
  Total := Empty
  Rel := Unit
  Partial := Empty
  Quantity := Empty
  totalArity x := nomatch x
  relInputs _ := [()]
  partialArity x := nomatch x
  quantityArity x := nomatch x

/-- The example has no Laws. -/
def presentation : PrimitivePresentation where
  signature := signature
  laws :=
    { LawName := Empty
      statement := fun x => nomatch x
      role := fun x => nomatch x }
  derived x := nomatch x

/-- The empty operation namespaces provide no generators for a comparison. -/
private theorem noOperation (op : Operation signature) : False := by
  cases op with
  | total n => exact nomatch n
  | partialOp n => exact nomatch n
  | quantity n => exact nomatch n

/-- The written unary atom at the identity sort map. -/
def atomR (r : signature.Rel) := (Translation.identity signature).relation r

/-- The chosen translation, including the empty lists of preservation trees. -/
def duplicate : Interpretation presentation.theory presentation.theory where
  onSort := id
  translation :=
    { operation := fun op => (noOperation op).elim
      relation := fun r => (atomR r).conj (atomR r)
      partialDomain := fun p => nomatch p }
  total n := nomatch n
  quantity n := nomatch n
  partialDefined n := nomatch n
  definedPartial n := nomatch n
  preserves n := nomatch n.val

/-- Elimination and introduction of the repeated conjunct. -/
def contraction {Γ : List signature.SortType} (p : Formula signature Γ) :
    DerivationPair presentation (p.conj p) p :=
  ⟨Derivation.andLeft (T := presentation.theory) p p,
    Derivation.andIntro (T := presentation.theory)
      (Derivation.refl (T := presentation.theory) p) (Derivation.refl (T := presentation.theory) p)⟩

/-- The comparison with the identity uses precisely these two trees. -/
def unitWitness : InterpretationWitness (P := presentation) (Q := presentation)
    duplicate (Interpretation.identity presentation.theory) where
  sortEq := rfl
  operation op := (noOperation op).elim
  relation r := contraction (atomR r)
  domain p := nomatch p

/-- The singleton context has only its first variable of the designated sort. -/
private theorem unary_position (s : Unit) (x y : Var [()] s) : x = y := by
  cases x with
  | here =>
    cases y with
    | here => rfl
    | there z => exact nomatch z
  | there z => exact nomatch z

/-- Reindexing the only argument of a unary relation gives the same atom. -/
private theorem unary_atom_eq (r : signature.Rel) (a b : Renaming [()] [()]) :
    Formula.atom (Atomic.rel (sig := signature) r (@a)) = Formula.atom (Atomic.rel r (@b)) := by
  apply congrArg (fun c : Renaming [()] [()] => Formula.atom (Atomic.rel (sig := signature) r (@c)))
  funext s x
  exact unary_position s _ _

/-- Translating the two occurrences of the atom gives four occurrences. -/
theorem comp_relation (r : signature.Rel) :
    (duplicate.comp duplicate).translation.relation r =
      ((atomR r).conj (atomR r)).conj ((atomR r).conj (atomR r)) := by
  apply congrArg₂ Formula.conj <;> apply congrArg₂ Formula.conj <;> exact unary_atom_eq r _ _

/-- The composition witness duplicates a conjunct in the forward direction
and eliminates the repetition in the backward direction. -/
def compWitness : InterpretationWitness (P := presentation) (Q := presentation)
    duplicate (duplicate.comp duplicate) where
  sortEq := rfl
  operation op := (noOperation op).elim
  relation r := by
    rw [comp_relation]
    let t := contraction ((atomR r).conj (atomR r))
    exact ⟨t.backward, t.forward⟩
  domain p := nomatch p

/-- Even the identity arrow uses the duplicated representative. -/
def family : TheoryPresentationData (Discrete Unit) where
  presentation _ := presentation
  representative _ := duplicate
  fixedSignature := signature
  fixedNames _ := ⟨SignatureNames.identity signature, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩
  fixedSorts _ _ := rfl
  identityWitness _ := unitWitness
  compositionWitness _ _ := compWitness

/-- The identity's reindexing of variables gives the same named unary atom. -/
theorem atomR_eq (r : signature.Rel) : atomR r = namedRelation r :=
  unary_atom_eq r _ _

/-- Fixed comparisons use the unit's very same contractions. -/
def permitted : family.DerivedFixedRepresentatives := fun _ =>
  { sorts := fun _ => rfl
    operation := fun op => (noOperation op).elim
    relation := fun r =>
      { contextEq := rfl
        trees := by
          have t := contraction (atomR r)
          exact (congrArg (fun q => DerivationPair presentation ((atomR r).conj (atomR r)) q)
            (atomR_eq r)) ▸ t }
    domain := fun p => nomatch p }

/-- The literal equality condition excludes this representative, even on
the full fixed vocabulary. -/
theorem not_literal (i : Discrete Unit) :
    ¬ FixedPrimitiveTranslation (family.sharedNames i i) (family.representative (𝟙 i)) := by
  intro literal
  have same : (atomR ()).conj (atomR ()) = namedRelation (S := signature) () := eq_of_heq (literal.relation ())
  cases same

/-- Retyping the conclusion of a pair preserves every declaration in its two original trees. -/
private theorem retyped_support {Γ : List signature.SortType} {p q q' : Formula signature Γ}
    (eqn : q = q') (t : DerivationPair presentation p q) :
    ((congrArg (fun r => DerivationPair presentation p r) eqn) ▸ t : DerivationPair presentation p q').support =
      t.support := by
  cases eqn
  rfl

/-- Every original admissible context survives: the extra fixed comparison
for R uses just the declarations already needed by its unit witness. -/
def supported (U : family.Ctx) : family.SupportedFixedCtx permitted := ⟨U, by
  intro i k f d kept
  have same : i = k := congrArg Discrete.mk (Discrete.eq_of_hom f)
  subst k
  cases d with
  | sort s => exact Set.singleton_subset_iff.mpr kept
  | relation r =>
    have support : family.fixedWitnessSupport permitted f (.relation r) = (unitWitness.relation r).support :=
      retyped_support (atomR_eq r) (contraction (atomR r))
    rw [support]
    exact U.property.2.1 i (.relation r) kept
  | total n => exact nomatch n
  | partialOp n => exact nomatch n
  | quantity n => exact nomatch n
  | law n => exact nomatch n⟩

/-- The supported fixed contexts in this example are exactly the original contexts. -/
def contextOrderIso : family.Ctx ≃o family.SupportedFixedCtx permitted where
  toFun := supported
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- All original contexts and comparison arrows are covered by one coherent
evaluation for every prescribed carrier and fixed unary relation. -/
def evaluation (M : Structure signature) := family.derivedFixedContextEvaluation permitted M

/-- At each original context this evaluation uses the duplicated representative. -/
theorem evaluation_app (M : Structure signature) (U : family.Ctx) :
    ((evaluation M).app (.mk (Opposite.op (supported U)))).toFunctor =
      (family.derivedFixedPrimitiveMode permitted (supported U) M).readout := rfl

end SHIGURE.SemanticChanges.FixedRelationRepresentativeExample
end
