import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedComparisonFixture
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedComparisonEquivalence

/-! # The original two-sort Copying examples in an actual chosen full context -/

noncomputable section

namespace SHIGURE.SemanticChanges.CopyingFixedChosenComparisonFixture

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory SetTheory DeclarationContext
open NativeCopyingTotalConsumers CopyingTheory.FixedExamples
open PrimitiveComparisonExamples CopyingPrimitiveExamples CopyingFixedComparisonFixture

/-- This copying example of Setup 7.1 uses a discrete theory category with one object. -/
abbrev Index := Discrete PUnit.{1}
/-- Both endpoint models lie in the fiber over this unique index in the example of Setup 7.1. -/
abbrev point : Index := Discrete.mk PUnit.unit

/-- The two-sort example for Construction 7.5 uses the primitive signature with no required Laws, so
each endpoint can choose its own relation and partial domain. -/
def presentation : PrimitivePresentation where
  signature := PrimitiveComparisonExamples.signature
  laws := ⟨Empty, Empty.elim, Empty.elim⟩
  derived n := nomatch n

/-- Use the identity interpretation of the two-sort theory for every arrow of the chosen family in
Setting 7.1. -/
private abbrev idRep := Interpretation.identity presentation.theory

/-- Choose derivations in both directions from interpretation equivalence for the unit and
composition witnesses of Setting 7.1. -/
private def witness {a b : Interpretation presentation.theory presentation.theory}
    (same : a.Equivalent b) : ComparisonWitness (P := presentation) (Q := presentation) a b where
  sorts := same.onSort_eq
  operation o :=
    ⟨Classical.choice (same.translation_equivalent.1 o).1,
      Classical.choice (same.translation_equivalent.1 o).2⟩
  relation r :=
    ⟨Classical.choice (same.translation_equivalent.2.1 r).1,
      Classical.choice (same.translation_equivalent.2.1 r).2⟩
  partialDomain p :=
    ⟨Classical.choice (same.translation_equivalent.2.2 p).1,
      Classical.choice (same.translation_equivalent.2.2 p).2⟩

/-- The original theory is selected by a genuine chosen interpretation family. -/
def chosen : ChosenInterpretations Index where
  presentation _ := presentation
  rep _ := idRep
  unit _ := witness (.refl idRep)
  composition _ _ := witness (Interpretation.id_comp idRep).symm
  identificationIndex := Empty
  identificationSource n := nomatch n
  identificationTarget n := nomatch n
  identificationLeft n := nomatch n
  identificationRight n := nomatch n
  identification n := nomatch n

/-- The full context in this instance of Setup 7.1 retains every declaration needed by the chosen
identity and composition witnesses. -/
abbrev declarations := DeclarationContext.full presentation

/-- The full contexts contain every declaration used by a comparison witness, discharging the
support checks of Setting 7.1. -/
private theorem witnessSupported {a b : Interpretation presentation.theory presentation.theory}
    (w : ComparisonWitness (P := presentation) (Q := presentation) a b) :
    ComparisonSupported w declarations declarations where
  operation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  relation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  partialDomain _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩

/-- All actual representatives, including their chosen unit and compositor
derivations, lie in the full declaration context. -/
def ctx : chosen.ClosedContextFamily :=
  ⟨fun _ => declarations, {
    representative := fun _ => representativeSupported_full _ _
    unit := fun _ => witnessSupported _
    composition := fun _ _ => witnessSupported _
    identificationLeft := fun n => nomatch n
    identificationRight := fun n => nomatch n
    identification := fun n => nomatch n }⟩

/-- The theory selected by the full context supplies the common vocabulary for the two endpoints of
Construction 7.5. -/
abbrev selectedTheory := Selected.theory declarations
/-- At `base`, the closed context gives the contravariant family of copying models used to form the
total category in Setup 7.1. -/
abbrev row := (chosen.copyingModels ctx (op base)).toPseudoFunctor'

/-- The names of the selected declaration context read the exact original vocabulary. -/
def toOriginal : Interpretation selectedTheory PrimitiveComparisonExamples.theory :=
  let named := (Selected.names declarations).toInterpretation (T := PrimitiveComparisonExamples.theory)
  { onSort := named.onSort
    translation := named.translation
    total := named.total
    quantity := named.quantity
    partialDefined := named.partialDefined
    definedPartial := named.definedPartial
    preserves n := nomatch n.val.val }

/-- In the full context for Construction 7.5, sort `true` names the shared Boolean value. -/
abbrev valueSort : selectedTheory.signature.SortType := ⟨true, Set.mem_univ _⟩

/-- Embed the operation-free value signature in the selected theory to share its value sort in
Construction 7.5. -/
private def selectedNames : Subsignature valueSignature selectedTheory.signature :=
  ⟨{ onSort := fun _ => valueSort
     onTotal := Empty.elim
     onRel := Empty.elim
     onPartial := Empty.elim
     onQuantity := Empty.elim
     totalArity n := nomatch n
     relInputs n := nomatch n
     partialArity n := nomatch n
     quantityArity n := nomatch n }, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _
      cases a
      cases b
      rfl
    all_goals
      intro n
      exact nomatch n⟩

/-- The same specified value sort is retained at the chosen index. -/
abbrev names : SharedNames chosen ctx valueSignature := fun _ => selectedNames

/-- Literal agreement on the sole value sort transfers the original fixed reduct through the full
context of Construction 7.5. -/
private theorem retainsNames : LiteralSharedSyntax toOriginal selectedNames valueNames where
  sorts := rfl
  operation o := by cases o <;> rename_i n <;> exact nomatch n
  relation n := nomatch n
  partialDomain n := nomatch n

/-- For the copying example of Setup 7.1, form constant models over the integers and pull them back
along the names of the full context. -/
def realize : Model PrimitiveComparisonExamples.theory ⥤ Models selectedTheory base :=
  Copying.constantCopyingModelFunctor PrimitiveComparisonExamples.theory ℤ ⋙ pullback toOriginal base

/-- The inclusion at `point` sends maps in the chosen fiber to changes over the identity
interpretation of Setup 7.1. -/
abbrev includeFiber := Pseudofunctor.CoGrothendieck.ι row point

/-- Realize the Set models and their maps in the total category of Setup 7.1 so that the comparison
squares of Construction 7.4 can be transported together. -/
def realizeTotal : Model PrimitiveComparisonExamples.theory ⥤ TotalCategory row :=
  realize ⋙ includeFiber

/-- For Construction 7.5, `retainsNames` transports the prescribed value reduct of `fixedSource` to
the source with full relation and domain. -/
theorem sourceFixed :
    HasFixedReduct chosen names valueData (realizeTotal.obj (model true true)) :=
  retainsNames.fixed_pullback CopyingTheory.FixedExamples.fixedSource

/-- For Construction 7.5, `retainsNames` transports the value reduct of `valueEndpoint` to the
target with restricted relation and domain. -/
theorem targetFixed :
    HasFixedReduct chosen names valueData (realizeTotal.obj (model false false)) :=
  retainsNames.fixed_pullback valueEndpoint

end SHIGURE.SemanticChanges.CopyingFixedChosenComparisonFixture
