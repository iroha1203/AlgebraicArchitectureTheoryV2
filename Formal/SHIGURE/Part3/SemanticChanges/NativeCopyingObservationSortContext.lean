import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedContextAction
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathObservationFixture

/-! # A genuine declaration restriction of the original unary observation theory -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.ObservationSortContext

open CategoryTheory SetTheory DeclarationContext CopyingTheory
open NativeSetFixedTheory.ObservationExamples (values)
open ObservationFixture (Index chosen ctx names point presentation)

/-- Both original sorts remain, while the two unary observation operation names are dropped. -/
def sorts : DeclarationContext presentation where
  declarations := Set.range (Declaration.sort (P := presentation))
  closed h := by
    obtain ⟨s, rfl⟩ := h
    rw [Declaration.sort_dependencies]
    exact Set.empty_subset _

/-- The context contains only sort declarations, so neither observation requires a totality
derivation after restriction in Setting 7.1. -/
private theorem noTotal (f : presentation.signature.Total) :
    Declaration.total f ∉ sorts.declarations := by
  rintro ⟨s, h⟩
  cases h

/-- Exclusion of totals and absence of partial operations and quantities remove all operation
support obligations in Setting 7.1. -/
private theorem noOperation (f : Operation presentation.signature) :
    Declaration.ofOperation f ∉ sorts.declarations := by
  cases f with
  | total t => exact noTotal t
  | partialOp p => exact nomatch p
  | quantity q => exact nomatch q

/-- The identity translation keeps both sorts and the restricted context has no operations, giving
the representative support of Setting 7.1. -/
private theorem representativeSupported :
    RepresentativeSupported (Interpretation.identity presentation.theory) sorts sorts where
  sorts _ h := h
  operations f h := (noOperation f h).elim
  relations r := nomatch r
  domains p := nomatch p
  total f h := (noTotal f h).elim
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves l := nomatch l.val

/-- With only sorts retained, every comparison witness satisfies the derivation support required for
units and composition in Setting 7.1. -/
private theorem comparisonSupported {I K : Interpretation presentation.theory presentation.theory}
    (c : ComparisonWitness I K) : ComparisonSupported c sorts sorts where
  operation f h := (noOperation f h).elim
  relation r := nomatch r
  partialDomain p := nomatch p

/-- The original representatives and their comparison trees give the actual closed restriction. -/
def selected : chosen.ClosedContextFamily :=
  ⟨fun _ => sorts, {
    representative := fun _ => representativeSupported
    unit := fun _ => comparisonSupported _
    composition := fun _ _ => comparisonSupported _
    identificationLeft := fun n => nomatch n
    identificationRight := fun n => nomatch n
    identification := fun n => nomatch n }⟩

/-- The selected theory includes into the original full context at each index. -/
theorem inside : selected ≤ ctx := fun _ _ _ => Set.mem_univ _

/-- The original true observation operation witnesses that the inclusion is proper. -/
theorem strictlySmaller : ¬ ctx ≤ selected := by
  intro h
  have present : Declaration.total (P := presentation) true ∈
      (ctx.val point).declarations := Set.mem_univ _
  exact noTotal true (h point present)

/-- Use either retained Boolean sort as the image of the value name to test shared syntax after
restriction in Construction 7.5. -/
private def selectedNames (b : Bool) : Subsignature values (Selected.signature sorts) where
  val := {
    onSort := fun _ => ⟨b, ⟨b, rfl⟩⟩
    onTotal := PEmpty.elim
    onRel := PEmpty.elim
    onPartial := PEmpty.elim
    onQuantity := PEmpty.elim
    totalArity n := nomatch n
    relInputs n := nomatch n
    partialArity n := nomatch n
    quantityArity n := nomatch n }
  property := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _
      cases a
      cases b
      rfl
    all_goals intro n
    all_goals exact PEmpty.elim n

/-- Use the same one-sort shared vocabulary with either original sort as its selected name. -/
abbrev sharedNames (b : Bool) : SharedNames chosen selected values := fun _ => selectedNames b

/-- Choosing the original value sort gives literal agreement under inclusion, supplying the shared
triangle of Construction 7.5. -/
private theorem sharedTriangle (i : Index) :
    PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation (inside i)))
      (sharedNames true i) (names i) := by
  apply LiteralSharedSyntax.quotient_triangle
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro f
    cases f <;> rename_i n <;> exact nomatch n
  · intro r
    exact nomatch r
  · intro p
    exact nomatch p

/-- The proper restriction preserves the original fixed value name and original allowed theory arrows. -/
def support : FixedContextSupport chosen (sharedNames true) names where
  inside := inside
  shared := sharedTriangle
  retained {i j f} _ := by
    have same : i = j := Discrete.ext (Discrete.eq_of_hom f)
    subst j
    have unit : f = 𝟙 i := Subsingleton.elim _ _
    rw [unit]
    exact SharedTheoryArrow.id chosen (sharedNames true) i

/-- Selecting the original state as the shared value fails the actual quotient triangle. -/
theorem rejectsStateAsValue :
    ¬ PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation (inside point)))
      (sharedNames false point) (names point) := by
  intro same
  change (sharedNames false point).val.ambientHom ≫
    Theory.ofInterpretation (contextInterpretation (inside point)) = (names point).val.ambientHom at same
  have hSort := congrArg Theory.sortMap same
  rw [Theory.sortMap_comp, SignatureNames.ambientHom_sortMap,
    SignatureNames.ambientHom_sortMap, Theory.sortMap_ofInterpretation] at hSort
  have conflict := congrArg Subtype.val (congrFun hSort ())
  change false = true at conflict
  exact Bool.false_ne_true conflict

/-- No supported restriction on these original names can substitute the state for the fixed value. -/
theorem rejectsWrongSupport : ¬ Nonempty (FixedContextSupport chosen (sharedNames false) names) := by
  rintro ⟨bad⟩
  have same : bad.inside = inside := Subsingleton.elim _ _
  apply rejectsStateAsValue
  simpa only [same] using bad.shared point

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.ObservationSortContext
