import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedContexts

/-! # Retaining one original tensor read, with all of its original carrier sorts -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.OneReadContext

open CategoryTheory TensorRealization

variable {k : Type u} {P Q : Presentation k}

/-- Keep every sort and the arity of one chosen read to test declaration restriction in Setup 7.1.
-/
private def signature (P : Presentation k) (o : P.signature.Total) : Signature.{u} where
  SortType := P.signature.SortType
  Total := PUnit
  Quantity := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  totalArity _ := P.signature.totalArity o
  quantityArity q := nomatch q
  relInputs r := nomatch r
  partialArity p := nomatch p

/-- Retain exactly the given original read and every carrier sort. -/
def context (P : Presentation k) (o : P.signature.Total) : Context P where
  selected := {
    signature := signature P o
    fullDomain := ⟨⟨PEmpty.elim⟩, ⟨PEmpty.elim⟩⟩
    LawName := PEmpty
    law l := nomatch l }
  names := ⟨{
    onSort := id
    onTotal := fun _ => o
    onQuantity := PEmpty.elim
    onRel := PEmpty.elim
    onPartial := PEmpty.elim
    totalArity f := by
      change ⟨(P.signature.totalArity o).inputs.map id, (P.signature.totalArity o).output⟩ =
        P.signature.totalArity o
      rw [List.map_id]
    quantityArity q := nomatch q
    relInputs r := nomatch r
    partialArity p := nomatch p },
    Function.injective_id, (by
      intro a b _
      change PUnit at a b
      exact Subsingleton.elim a b), (fun {r _} _ => nomatch r),
    (fun {p _} _ => nomatch p), (fun {q _} _ => nomatch q)⟩
  lawName := PEmpty.elim
  injectiveLaw := fun {l _} _ => nomatch l
  law_eq l := nomatch l

/-- This context keeps every original sort and its carrier. -/
theorem retainsSort (o : P.signature.Total) (s : P.signature.SortType) :
    Declaration.sort s ∈ (context P o).kept :=
  ⟨s, rfl⟩

/-- The selected total declaration is present in the retained signature. -/
theorem retainsRead (o : P.signature.Total) : Declaration.total o ∈ (context P o).kept :=
  ⟨PUnit.unit, rfl⟩

/-- A different total declaration is absent from the retained signature. -/
theorem dropsOtherRead (o q : P.signature.Total) (other : q ≠ o) :
    Declaration.total q ∉ (context P o).kept :=
  fun ⟨_, h⟩ => other h.symm

/-- The declaration support of the selected read respects heterogeneous equality at equal shapes. -/
private theorem sameSupport (Q : Presentation k)
    {X Y X' Y' : TensorShape Q.signature.SortType}
    {e : TensorExpression k Q.signature X Y} {e' : TensorExpression k Q.signature X' Y'}
    (inputs : X = X') (output : Y = Y') (h : HEq e e') :
    expressionSupport Q e = expressionSupport Q e' :=
  expressionSupport_eq_of_heq Q inputs output h

variable [CommRing k]

/-- For substitution by names, identify the translated support with that of the named target read to
check Setup 7.1. -/
private theorem namedReadSupport (i : Interpretation P Q) (n : SignatureNames P.signature Q.signature)
    (named : i.toSubstitution = Substitution.ofNames n) (o : P.signature.Total) :
    expressionSupport Q (i.total o) = expressionSupport Q (TensorExpression.total (n.onTotal o)) := by
  have pointwise {l r : Substitution k P.signature Q.signature} (e : l = r) :
      HEq (l.total o) (r.total o) := by cases e; rfl
  have sorts : i.onSort = n.onSort := congrArg Substitution.onSort named
  have inputs := (congrArg (fun f => TensorShape.arguments ((P.signature.totalArity o).inputs.map f)) sorts).trans
    (congrArg (fun d : Arity Q.signature.SortType => TensorShape.arguments d.inputs) (n.totalArity o))
  have output := (congrArg (fun f => TensorShape.sort (f (P.signature.totalArity o).output)) sorts).trans
    (congrArg (fun d : Arity Q.signature.SortType => TensorShape.sort d.output) (n.totalArity o))
  exact sameSupport Q inputs output
    ((pointwise (l := i.toSubstitution) (r := Substitution.ofNames n) named).trans (RetainedPointwise.namedTotal n o))

/-- The original translated read's actual support belongs to its selected target context. -/
theorem supported (i : Interpretation P Q) (n : SignatureNames P.signature Q.signature)
    (named : i.toSubstitution = Substitution.ofNames n) (o : P.signature.Total) :
    Supported i (context P o) (context Q (n.onTotal o)) where
  sorts _ := retainsSort _ _
  total _ := by
    change expressionSupport Q (i.total o) ⊆ _
    rw [namedReadSupport i n named o]
    intro d hd
    change d ∈ Declaration.sort '' (shapeSorts _ ∪ shapeSorts _) ∪ {Declaration.total (n.onTotal o)} at hd
    rcases hd with ⟨s, _, rfl⟩ | hd
    · exact retainsSort _ s
    · change d = Declaration.total (n.onTotal o) at hd
      subst d
      exact retainsRead _
  quantity q := nomatch q
  laws l := nomatch l

/-- Keeping a different target read fails the original program-support condition. -/
theorem unsupported (i : Interpretation P Q) (n : SignatureNames P.signature Q.signature)
    (named : i.toSubstitution = Substitution.ofNames n) (o : P.signature.Total)
    (wrong : Q.signature.Total) (different : n.onTotal o ≠ wrong) :
    ¬ Supported i (context P o) (context Q wrong) := by
  intro h
  have supposed := h.total PUnit.unit
  change expressionSupport Q (i.total o) ⊆ _ at supposed
  rw [namedReadSupport i n named o] at supposed
  apply dropsOtherRead wrong (n.onTotal o) different
  apply supposed
  exact Or.inr rfl

/-- Restrict an actual name map to the given source read and its original translated target read. -/
def names (n : SignatureNames P.signature Q.signature) (o : P.signature.Total) :
    SignatureNames (context P o).selected.signature (context Q (n.onTotal o)).selected.signature where
  onSort := n.onSort
  onTotal := id
  onQuantity := PEmpty.elim
  onRel := PEmpty.elim
  onPartial := PEmpty.elim
  totalArity _ := n.totalArity o
  quantityArity q := nomatch q
  relInputs r := nomatch r
  partialArity p := nomatch p

/-- The supported restriction of the original program is exactly the named selected read. -/
theorem restricted_substitution (i : Interpretation P Q) (n : SignatureNames P.signature Q.signature)
    (named : i.toSubstitution = Substitution.ofNames n) (o : P.signature.Total) :
    (restrictedInterpretation i (context P o) (context Q (n.onTotal o))
      (supported i n named o)).toSubstitution = Substitution.ofNames (names n o) := by
  let U := context P o
  let V := context Q (n.onTotal o)
  let h := supported i n named o
  let s := Substitution.ofNames (k := k) (names n o)
  change restrictedPrograms i U V h = s
  refine (restrictedPrograms_exists i U V h).unique (restrictedPrograms_spec i U V h) ?_
  refine ⟨?_, ?_, fun q => nomatch q⟩
  · intro a
    exact (congrFun (congrArg Substitution.onSort named) a).symm
  · intro f
    have included := (comp_names_inner_total (Substitution.ofNames (k := k) V.names.val) (names n o) f)
    have terms : HEq (((Substitution.ofNames V.names.val).comp s).total f)
        ((Substitution.ofNames (k := k) n).total o) :=
      included.trans ((RetainedPointwise.namedTotal V.names.val ((names n o).onTotal f)).trans
        (RetainedPointwise.namedTotal n o).symm)
    have original {a b : Substitution k P.signature Q.signature} (e : a = b) :
        HEq (a.total o) (b.total o) := by cases e; rfl
    exact (heq_of_eq (Substitution.ofNames_expression V.names.val (s.total f))).symm.trans
      ((substitution_comp_total_heq s (.ofNames V.names.val) f).symm.trans
        (terms.trans (original (a := i.toSubstitution) (b := Substitution.ofNames n) named).symm))

end SHIGURE.SemanticChanges.TensorTheory.OneReadContext
