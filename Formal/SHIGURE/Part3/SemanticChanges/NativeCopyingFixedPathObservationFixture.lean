import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathObservation
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedObservationExamples

/-! # The actual two-observation Copying model in a chosen full context -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.ObservationFixture

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory DeclarationContext
open NativeSetFixedTheory (DesignatedObservation ObservationSort)
open NativeSetFixedTheory.ObservationExamples
  (ambient values theory copiedTarget observation copiedTarget_observation)

/-- The singleton category indexing the original selected observation theory. -/
abbrev Index := Discrete PUnit.{1}
/-- The original selected theory index of the unary observation fixture. -/
abbrev point : Index := Discrete.mk PUnit.unit

/-- The primitive presentation of the original unary observation fixture. -/
def presentation : PrimitivePresentation where
  signature := ambient
  laws := ⟨Empty, Empty.elim, Empty.elim⟩
  derived n := nomatch n

/-- Represent every index arrow by the identity of the two-observation theory for the full context
of Setting 7.1. -/
private abbrev idRep := Interpretation.identity presentation.theory

/-- Choose the two operation derivations from interpretation equivalence to witness the Setting 7.1
comparisons for this signature. -/
private def witness {a b : Interpretation presentation.theory presentation.theory}
    (same : a.Equivalent b) : ComparisonWitness (P := presentation) (Q := presentation) a b where
  sorts := same.onSort_eq
  operation o :=
    ⟨Classical.choice (same.translation_equivalent.1 o).1,
      Classical.choice (same.translation_equivalent.1 o).2⟩
  relation n := nomatch n
  partialDomain n := nomatch n

/-- The original observations are retained in an actual chosen interpretation diagram. -/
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

/-- Retain all declarations of the original unary observation presentation. -/
abbrev declarations := DeclarationContext.full presentation

/-- Full declarations retain both operation derivations, giving support for the unit and composition
comparisons of Setting 7.1. -/
private theorem witnessSupported {a b : Interpretation presentation.theory presentation.theory}
    (w : ComparisonWitness (P := presentation) (Q := presentation) a b) :
    ComparisonSupported w declarations declarations where
  operation _ _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  relation n _ := nomatch n
  partialDomain n _ := nomatch n

/-- The closed declaration context over the chosen original interpretations. -/
def ctx : chosen.ClosedContextFamily :=
  ⟨fun _ => declarations, {
    representative := fun _ => representativeSupported_full _ _
    unit := fun _ => witnessSupported _
    composition := fun _ _ => witnessSupported _
    identificationLeft := fun n => nomatch n
    identificationRight := fun n => nomatch n
    identification := fun n => nomatch n }⟩

/-- The original theory on the selected unary observation context. -/
abbrev selectedTheory := Selected.theory declarations

/-- Name the sort labelled true in the full context as the shared value sort for both observations
of Construction 7.5. -/
private def selectedNames : Subsignature values selectedTheory.signature where
  val := {
    onSort := fun _ => ⟨true, Set.mem_univ _⟩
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

/-- The same original fixed value names at every selected theory index. -/
abbrev names : SharedNames chosen ctx values := fun _ => selectedNames

/-- The two original unary observations lifted to their actual full declaration names. -/
def selectedObservation (b : Bool) : DesignatedObservation (observationTheory names point) () where
  names := {
    onSort := fun s => ⟨(observation b).names.onSort s, Set.mem_univ _⟩
    onTotal := fun _ => ⟨b, Set.mem_univ _⟩
    onRel := PEmpty.elim
    onPartial := PEmpty.elim
    onQuantity := PEmpty.elim
    totalArity _ := rfl
    relInputs n := nomatch n
    partialArity n := nomatch n
    quantityArity n := nomatch n }
  valueSort := rfl

/-- Read the full selected presentation in the original ambient theory. -/
def toOriginal : Interpretation selectedTheory theory.theory :=
  let n := (Selected.names declarations).toInterpretation (T := theory.theory)
  { onSort := n.onSort
    translation := n.translation
    total := n.total
    quantity := n.quantity
    partialDefined := n.partialDefined
    definedPartial := n.definedPartial
    preserves n := nomatch n.val.val }

/-- Identify composition of selected names with the inclusion of theories to check both naming
triangles in Setting 7.1. -/
private theorem original_names_comp {L : Signature}
    (f : SignatureNames L selectedTheory.signature) :
    ((Selected.names declarations).comp f).ambientHom =
      f.ambientHom ≫ Theory.ofInterpretation toOriginal := by
  let g := Selected.names declarations
  apply (Theory.ofInterpretation_eq_iff _ (toOriginal.comp (f.toInterpretation (T := selectedTheory)))).2
  refine Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.of_formula ?_)
  intro Γ p
  have composed := (g.comp f).formulaComparison (T := theory.theory) p
  have first := f.formulaComparison (T := selectedTheory) p
  have translated := toOriginal.translate_equivalent
    (Derivation.Equivalent.of_derivations first.1 first.2)
  have second := g.formulaComparison (T := theory.theory) (f.formula p)
  have successive := translated.trans (Derivation.Equivalent.of_derivations second.1 second.2)
  have literal : Derivation.Equivalent theory.theory ((g.comp f).toTranslation.formula p)
      ((g.toTranslation.formula (f.toTranslation.formula p)).castContext
        (List.map_map (l := Γ) (f := f.onSort) (g := g.onSort))) := by
    have successiveCast := successive.castContext
      (List.map_map (l := Γ) (f := f.onSort) (g := g.onSort))
    rw [← SignatureNames.formula_comp g f p] at successiveCast
    exact (Derivation.Equivalent.of_derivations composed.1 composed.2).trans successiveCast.symm
  exact literal.trans (g.toTranslation.comp_formula_equivalent
    (S := L.emptyTheory) (T := selectedTheory) (U := theory.theory) f.toTranslation p).symm

/-- Reduce the Construction 7.5 naming triangles to equality on the five kinds of signature names by
proof irrelevance. -/
private theorem names_ext {S T : Signature} (f g : SignatureNames S T)
    (sorts : f.onSort = g.onSort) (totals : f.onTotal = g.onTotal)
    (relations : f.onRel = g.onRel) (partials : f.onPartial = g.onPartial)
    (quantities : f.onQuantity = g.onQuantity) : f = g := by
  cases f
  cases g
  cases sorts
  cases totals
  cases relations
  cases partials
  cases quantities
  rfl

/-- Agreement of selected and original value names under inclusion allows the copied target to
furnish the fixed endpoint in Setting 7.1. -/
private theorem selected_shared :
    PreservesSharedTheoryTriangle (Theory.ofInterpretation toOriginal) (names point) theory.names := by
  change (names point).val.ambientHom ≫ Theory.ofInterpretation toOriginal = theory.names.val.ambientHom
  rw [← original_names_comp]
  apply congrArg (fun f : SignatureNames values ambient => f.ambientHom (T := theory.theory))
  apply names_ext
  · funext n
    cases n
    rfl
  all_goals funext n
  all_goals exact PEmpty.elim n

/-- The selected observation names read back the two original unary observations. -/
theorem selected_designated (b : Bool) :
    (selectedObservation b).CopyingCompatible (observation b) toOriginal := by
  change (selectedObservation b).names.ambientHom ≫ Theory.ofInterpretation toOriginal =
    (observation b).names.ambientHom
  rw [← original_names_comp]
  apply congrArg (fun f : SignatureNames NativeSetFixedTheory.observationSignature ambient =>
    f.ambientHom (T := theory.theory))
  apply names_ext
  · funext n
    cases n <;> rfl
  · funext n
    cases n
    rfl
  all_goals funext n
  all_goals exact PEmpty.elim n

/-- The integer scheme of the original unary observation model. -/
abbrev base := Spec (CommRingCat.of ℤ)
/-- Construction 7.5 copying fixture. The identity over the integral base gives the test object for
evaluating both observation maps globally. -/
abbrev test := Over.mk (𝟙 base)

/-- The fixed value sheaf structure of the original unary observation fixture. -/
abbrev data : SheafStructure values (Scheme.zariskiTopology.over base) :=
  Copying.restrictDeclarations theory.names.val copiedTarget.model.obj

/-- The same original independent target, viewed in the full selected context. -/
def endpoint : FixedCopyingModel (names point) data :=
  fixedQuotientEndpoint selected_shared copiedTarget

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.ObservationFixture
