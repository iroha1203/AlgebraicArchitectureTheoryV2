import Formal.SHIGURE.Part3.SemanticChanges.CopyingChosenContextAdapter

/-! # The original Boolean state and a nullary relation with proper restriction -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingBooleanRelationContext
open CategoryTheory SemanticChanges DeclarationContext
open SetTheory

/-- Preserve a genuine state carrier as well as the written nullary relation. -/
def signature : Signature where
  SortType := Unit
  Total := Empty
  totalArity e := nomatch e
  Rel := Unit
  relInputs _ := []
  Partial := Empty
  partialArity e := nomatch e
  Quantity := Empty
  quantityArity e := nomatch e

/-- The same independent nullary relation leaves state collapse and negation lawful. -/
def presentation : PrimitivePresentation where
  signature := signature
  laws := ⟨Empty, Empty.elim, Empty.elim⟩
  derived e := nomatch e

/-- The selected theory reuses the actual identity interpretation. -/
abbrev representative := Interpretation.identity presentation.theory

/-- The nullary relation has no variables to rename, so composing identity translations leaves its
formula unchanged for the comparison in Setting 7.1. -/
private theorem relationComposite (r : Unit) :
    (representative.comp representative).translation.relation r =
      representative.translation.relation r := by
  change Formula.atom (Atomic.rel (sig := signature) r _) =
    Formula.atom (Atomic.rel (sig := signature) r _)
  apply congrArg (fun s : Renaming ([] : List signature.SortType) [] =>
    Formula.atom (Atomic.rel (sig := signature) r s))
  funext s v
  exact nomatch v

/-- Supply the unit comparison of Setting 7.1 for the Boolean identity interpretation by reflexivity
on the sole relation. -/
private def unitWitness : ComparisonWitness representative representative where
  sorts := rfl
  operation f := by cases f <;> rename_i e <;> exact nomatch e
  relation r := ⟨.refl _, .refl _⟩
  partialDomain e := nomatch e

/-- Build the composition comparison of Setting 7.1 from the unchanged nullary formula and the
absence of operations in the Boolean signature. -/
private def compWitness :
    ComparisonWitness representative (representative.comp representative) where
  sorts := rfl
  operation f := by cases f <;> rename_i e <;> exact nomatch e
  relation r := by
    change Derivation presentation.theory (representative.translation.relation r)
        ((representative.comp representative).translation.relation r) ×
      Derivation presentation.theory ((representative.comp representative).translation.relation r)
        (representative.translation.relation r)
    rw [relationComposite]
    exact ⟨.refl _, .refl _⟩
  partialDomain e := nomatch e

/-- The original representatives and both original comparison trees are specified. -/
def choices : ChosenInterpretations (Discrete Unit) where
  presentation _ := presentation
  rep _ := representative
  unit _ := unitWitness
  composition _ _ := compWitness
  identificationIndex := Empty
  identificationSource e := nomatch e
  identificationTarget e := nomatch e
  identificationLeft e := nomatch e
  identificationRight e := nomatch e
  identification e := nomatch e

/-- The smaller context retains the original state sort and omits the original relation. -/
def stateOnly : DeclarationContext presentation where
  declarations := {Declaration.sort ()}
  closed kept := by
    have same := Set.mem_singleton_iff.mp kept
    subst same
    rw [Declaration.sort_dependencies]
    exact Set.empty_subset _

/-- The singleton context contains only a sort, excluding the relation and making the restriction in
Construction 7.5 proper. -/
private theorem stateOnlyNoRelation (r : Unit) :
    Declaration.relation r ∉ stateOnly.declarations := by
  intro h
  have same := Set.mem_singleton_iff.mp h
  cases same

/-- Verify support in Construction 7.5 for the identity translation on the retained state sort, with
no laws or operations to check. -/
private theorem representativeStateOnly :
    RepresentativeSupported representative stateOnly stateOnly where
  sorts _ h := h
  operations f _ := by cases f <;> rename_i e <;> exact nomatch e
  relations r h := (stateOnlyNoRelation r h).elim
  domains e := nomatch e
  total e := nomatch e
  quantity e := nomatch e
  partialDefined e := nomatch e
  definedPartial e := nomatch e
  preserves e := nomatch e.val

/-- For Construction 7.5, the state context retains no relation or operation, so both comparison
trees in the restricted family are supported. -/
private theorem comparisonStateOnly {I K : Interpretation presentation.theory presentation.theory}
    (c : ComparisonWitness I K) : ComparisonSupported c stateOnly stateOnly where
  operation f _ := by cases f <;> rename_i e <;> exact nomatch e
  relation r h := (stateOnlyNoRelation r h).elim
  partialDomain e := nomatch e

/-- The full context contains every dependency of any comparison witness, giving the unit and
composition support required by Construction 7.5. -/
private theorem comparisonFull {I K : Interpretation presentation.theory presentation.theory}
    (c : ComparisonWitness I K) :
    ComparisonSupported c (DeclarationContext.full presentation)
      (DeclarationContext.full presentation) where
  operation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  relation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  partialDomain _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩

/-- The original retained relation and state context is actually closed. -/
def retained : choices.ClosedContextFamily :=
  ⟨fun _ => DeclarationContext.full presentation, {
    representative := fun _ => representativeSupported_full _ _
    unit := fun _ => comparisonFull unitWitness
    composition := fun _ _ => comparisonFull compWitness
    identificationLeft := fun e => nomatch e
    identificationRight := fun e => nomatch e
    identification := fun e => nomatch e }⟩

/-- Restriction keeps the state actions under the original representatives. -/
def restricted : choices.ClosedContextFamily :=
  ⟨fun _ => stateOnly, {
    representative := fun _ => representativeStateOnly
    unit := fun _ => comparisonStateOnly unitWitness
    composition := fun _ _ => comparisonStateOnly compWitness
    identificationLeft := fun e => nomatch e
    identificationRight := fun e => nomatch e
    identification := fun e => nomatch e }⟩

/-- The genuine inclusion forgets the written relation and keeps the state sort. -/
theorem restricted_le_retained : restricted ≤ retained := fun _ _ _ => Set.mem_univ _

/-- The selected extension is proper at the original relation name. -/
theorem proper_restriction : ¬ retained ≤ restricted := by
  intro h
  have present : Declaration.relation (P := presentation) () ∈
      (retained.val (Discrete.mk ())).declarations := Set.mem_univ _
  exact stateOnlyNoRelation () (h (Discrete.mk ()) present)

/-- For the Boolean example of Theorem 8.12, selecting the full context keeps the state sort
and nullary relation together in the theory to be copied. -/
abbrev oldTheory := Selected.theory (DeclarationContext.full presentation)

/-- The full context of Construction 7.5 contains the unique nullary relation of this example.
Its selected name indexes the section used for evaluation. -/
abbrev relationName : oldTheory.signature.Rel := ⟨(), Set.mem_univ _⟩

/-- The state sort retained under the restriction of Construction 7.5 lets us test model maps
on individual Booleans before copying. -/
abbrev stateName : oldTheory.signature.SortType := ⟨(), Set.mem_univ _⟩

/-- A real Boolean carrier with the same true nullary relation. -/
def nativeModel : Model oldTheory where
  obj := {
    carrier _ := Bool
    total e := nomatch e.val
    relation _ := Set.univ
    partialDomain e := nomatch e.val
    partialValue e := nomatch e.val
    quantity e := nomatch e.val }
  property e := nomatch e.val.val

/-- Functions of the Boolean state preserve the genuine nullary relation. -/
def nativeStateMap (f : Bool → Bool) : nativeModel ⟶ nativeModel :=
  ObjectProperty.homMk {
    onSort _ := f
    total_comm e := nomatch e.val
    relation_mem _ _ _ := Set.mem_univ _
    partial_mem e := nomatch e.val
    partial_comm e := nomatch e.val
    quantity_comm e := nomatch e.val }

/-- Boolean negation is a nontrivial original native state automorphism. -/
def nativeFlip : nativeModel ≅ nativeModel where
  hom := nativeStateMap Bool.not
  inv := nativeStateMap Bool.not
  hom_inv_id := by
    apply Model.hom_ext
    intro _ x
    cases x <;> rfl
  inv_hom_id := by
    apply Model.hom_ext
    intro _ x
    cases x <;> rfl

/-- For the comparison illustrating Definition 8.11, evaluating negation at `false`
distinguishes its state component from the identity before copying. -/
theorem nativeFlip_nonidentity : nativeFlip.hom ≠ 𝟙 nativeModel := by
  intro same
  have impossible := congrArg (fun k : nativeModel ⟶ nativeModel =>
    k.hom.onSort stateName false) same
  exact Bool.false_ne_true impossible.symm

/-- The same primitive collapse identifies the two original states. -/
abbrev nativeCollapse := nativeStateMap (fun _ => false)

/-- To illustrate the edges allowed by Definition 8.11, take the Boolean collapse. Its constant
state map identifies two distinct inputs, ruling out a left inverse. -/
theorem nativeCollapse_noninvertible : ¬ IsIso nativeCollapse := by
  intro h
  letI := h
  have leftInv := IsIso.hom_inv_id nativeCollapse
  have h0 := congrArg (fun k : nativeModel ⟶ nativeModel =>
    k.hom.onSort stateName false) leftInv
  have h1 := congrArg (fun k : nativeModel ⟶ nativeModel =>
    k.hom.onSort stateName true) leftInv
  change (inv nativeCollapse).hom.onSort stateName false = false at h0
  change (inv nativeCollapse).hom.onSort stateName false = true at h1
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- This is the nontrivial original comparison square, before sheaf interpretation. -/
theorem nativeFlip_collapse : nativeFlip.hom ≫ nativeCollapse = nativeCollapse := by
  apply Model.hom_ext
  intro _ _
  rfl

end SHIGURE.ConstrainedChanges.CopyingBooleanRelationContext
end
