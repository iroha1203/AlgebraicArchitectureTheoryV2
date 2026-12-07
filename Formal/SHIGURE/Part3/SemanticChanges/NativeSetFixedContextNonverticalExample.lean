import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextSelectedLaws
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveCarrierExamples
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryEmptyExamples

/-! # A nonvertical actual fixed Set restriction and a rejected under triangle

There are two original allowed indices. The selected smaller contexts
keep one fixed sort and one variable sort and discard the spare sort.
Their supported identity representatives act on the original nonidentity
index arrow. The same ordinary closed family cannot assign different
original fixed names at the two ends of that arrow.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedContextNonverticalExample

open CategoryTheory SetTheory DeclarationContext NativeSetFixedTheory
open NativeSetTotalConsumers

private abbrev K := NameOnlyFullExamples.emptyCarrierSignature
private abbrev D := ClosedFixedTheoryEmptyExamples.boolStructure
private abbrev J := Fin 2

private def presentation : PrimitivePresentation where
  signature := PrimitiveCarrierExamples.signature (Option Bool)
  laws := ⟨Empty, Empty.elim, Empty.elim⟩
  derived e := nomatch e

private abbrev idRep := Interpretation.identity presentation.theory

private def witness (a b : Interpretation presentation.theory presentation.theory)
    (same : a.onSort = b.onSort) : ComparisonWitness a b where
  sorts := same
  operation o := by cases o <;> rename_i n <;> exact nomatch n
  relation n := nomatch n
  partialDomain n := nomatch n

private theorem witnessSupported (a b : Interpretation presentation.theory presentation.theory)
    (same : a.onSort = b.onSort) (U : DeclarationContext presentation) :
    ComparisonSupported (witness a b same) U U where
  operation o _ := by cases o <;> rename_i n <;> exact nomatch n
  relation n _ := nomatch n
  partialDomain n _ := nomatch n

/-- A genuine nonidentity allowed index arrow between two originally specified presentations. -/
def chosen : ChosenInterpretations J where
  presentation _ := presentation
  rep _ := idRep
  unit _ := witness _ _ rfl
  composition _ _ := witness _ _ rfl
  identificationIndex := Empty
  identificationSource n := nomatch n
  identificationTarget n := nomatch n
  identificationLeft n := nomatch n
  identificationRight n := nomatch n
  identification n := nomatch n

private def proper : DeclarationContext presentation where
  declarations := {d | d = .sort none ∨ d = .sort (some false)}
  closed := by
    intro d kept
    rcases kept with rfl | rfl
    · rw [Declaration.sort_dependencies]
      exact Set.empty_subset _
    · rw [Declaration.sort_dependencies]
      exact Set.empty_subset _

private theorem supported (U : DeclarationContext presentation) : RepresentativeSupported idRep U U where
  sorts _ keep := keep
  operations o _ := by cases o <;> rename_i n <;> exact nomatch n
  relations n _ := nomatch n
  domains n _ := nomatch n
  total n _ := nomatch n
  quantity n _ := nomatch n
  partialDefined n _ := nomatch n
  definedPartial n _ := nomatch n
  preserves n _ := nomatch n.val

private def ctx (U : DeclarationContext presentation) : chosen.ClosedContextFamily :=
  ⟨fun _ => U, {
    representative := fun _ => supported U
    unit := fun _ => witnessSupported _ _ rfl U
    composition := fun _ _ => witnessSupported idRep (idRep.comp idRep) rfl U
    identificationLeft := fun n => nomatch n
    identificationRight := fun n => nomatch n
    identification := fun n => nomatch n }⟩

private abbrev small := ctx proper
private abbrev large := ctx (DeclarationContext.full presentation)

private theorem inside : small ≤ large := fun _ => Set.subset_univ _

private def fixedNames {U : DeclarationContext presentation} (s : Selected.SortName U) :
    Subsignature K (Selected.signature U) :=
  ⟨{ onSort := fun _ => s
     onTotal := fun n => nomatch n
     onRel := fun n => nomatch n
     onPartial := fun n => nomatch n
     onQuantity := fun n => nomatch n
     totalArity := fun n => nomatch n
     relInputs := fun n => nomatch n
     partialArity := fun n => nomatch n
     quantityArity := fun n => nomatch n }, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _
      cases a
      cases b
      rfl
    all_goals
      intro n
      exact nomatch n⟩

private theorem selectedId (U : DeclarationContext presentation) {i k : J} (v : i ⟶ k) :
    (chosen.restrictedTheoryFunctor (ctx U).val (ctx U).property).map v =
      𝟙 (Selected.theory U) := by
  rw [chosen.restrictedTheoryFunctor_map, ← Theory.ofInterpretation_id]
  apply (Theory.ofInterpretation_eq_iff _ _).2
  refine Interpretation.Equivalent.of_translation ?_ ?_
  · funext s
    apply Subtype.ext
    rfl
  · apply Translation.Equivalent.of_primitives
    · intro o
      cases o <;> rename_i n <;> exact nomatch n.val
    · intro n
      exact nomatch n.val
    · intro n
      exact nomatch n.val

private theorem sameFixed (U : DeclarationContext presentation) (n : Subsignature K (Selected.signature U)) :
    PreservesNames chosen (ctx U) (fun _ => n) := by
  intro i k v
  rw [selectedId U v]
  change n.val.ambientHom ≫ 𝟙 (Selected.theory U) = n.val.ambientHom
  exact CategoryTheory.Category.comp_id _

private abbrev smallNames := fixedNames (⟨none, Or.inl rfl⟩ : Selected.SortName proper)

private def retained : Retained (K := K) chosen small large inside where
  names _ := smallNames
  smallFixed := sameFixed proper smallNames
  largeFixed := sameFixed (DeclarationContext.full presentation) (retainedContextNames (inside 0) smallNames)

/-- The smaller supported contexts really discard an original declaration. -/
theorem proper_restriction : Declaration.sort (some true) ∉ (small.val 0).declarations := by
  intro keep
  let forgotten : Declaration presentation := .sort (some true)
  change forgotten = .sort none ∨ forgotten = .sort (some false) at keep
  rcases keep with keep | keep
  · have sorts := Declaration.sort.inj keep
    change (some true : Option Bool) = none at sorts
    exact Bool.noConfusion (congrArg (fun x : Option Bool => x.isSome) sorts)
  · have sorts := Declaration.sort.inj keep
    change (some true : Option Bool) = some false at sorts
    exact Bool.noConfusion (Option.some.inj sorts)

private def carrierModel : Model (Selected.theory (DeclarationContext.full presentation)) :=
  ⟨{ carrier := fun _ => Bool
     total n := nomatch n.val
     relation n := nomatch n.val
     partialDomain n := nomatch n.val
     partialValue n := nomatch n.val
     quantity n := nomatch n.val }, by
    intro n
    exact nomatch n.val.val⟩

private def model : (retained.large.obj 0).fixedModels D :=
  ⟨carrierModel, by
    refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
    · funext n; exact nomatch n
    · funext n; exact nomatch n
    · funext n; exact nomatch n
    · exact Function.hfunext (by rfl) (fun n _ _ => nomatch n)
    · funext n; exact nomatch n⟩

/-- The nonidentity arrow of the original context index. -/
abbrev jump : (0 : J) ⟶ 1 := homOfLE (by decide)

private theorem jumpTheory :
    retained.large.map jump = 𝟙 (retained.large.obj (0 : J)) := by
  apply ClosedFixedTheory.Hom.ext
  exact selectedId (DeclarationContext.full presentation) jump

/-- An actual total state over the original nonvertical index arrow. -/
def originalArrow : Arrow (TotalCategory (semantics retained.large D)) :=
  Arrow.mk (show (⟨0, model⟩ : TotalCategory (semantics retained.large D)) ⟶ ⟨1, model⟩ from
    ⟨jump, by
      change model ⟶ (ClosedFixedTheory.pullback D (retained.large.map jump)).obj model
      rw [jumpTheory]
      exact (ClosedFixedTheory.eta D _).hom.app model⟩)

/-- The original total arrow read in the primitive comparison presentation. -/
abbrev originalRaw : RawChange retained.large D := (rawArrowEquiv retained.large D).symm originalArrow

/-- The two original theory indices remain distinct after actual context restriction. -/
theorem restricted_is_nonvertical :
    (arrow retained.small D (retained.restrictRaw D originalRaw)).left.base ≠
      (arrow retained.small D (retained.restrictRaw D originalRaw)).right.base := by
  have readback : arrow retained.large D originalRaw = originalArrow :=
    (rawArrowEquiv retained.large D).apply_symm_apply _
  rw [retained.restrictRaw_arrow, readback]
  change (0 : J) ≠ 1
  decide

private def mismatchedNames (i : J) :
    Subsignature K (Selected.signature (large.val i)) :=
  if i = 0 then fixedNames ⟨none, Set.mem_univ _⟩
  else fixedNames ⟨some true, Set.mem_univ _⟩

/-- The same ordinary supported family rejects the quotient fixed triangle
when its two permitted endpoints prescribe different original fixed names. -/
theorem mismatchedNames_not_fixed : ¬ PreservesNames chosen large mismatchedNames := by
  intro holds
  have triangle := holds jump
  rw [selectedId (DeclarationContext.full presentation) jump] at triangle
  let first : K.emptyTheory ⟶ Selected.theory (full presentation) :=
    (mismatchedNames (0 : J)).val.ambientHom
  have unit : first ≫ 𝟙 (Selected.theory (full presentation)) = first :=
    CategoryTheory.Category.comp_id first
  have equal : first = (mismatchedNames (1 : J)).val.ambientHom :=
    unit.symm.trans triangle
  dsimp only [first] at equal
  have sorts := congrArg Theory.sortMap equal
  rw [SignatureNames.ambientHom_sortMap, SignatureNames.ambientHom_sortMap] at sorts
  have point := congrArg Subtype.val (congrFun sorts ())
  change (none : Option Bool) = some true at point
  exact Bool.noConfusion (congrArg (fun x : Option Bool => x.isSome) point)

end SHIGURE.SemanticChanges.NativeSetFixedContextNonverticalExample
