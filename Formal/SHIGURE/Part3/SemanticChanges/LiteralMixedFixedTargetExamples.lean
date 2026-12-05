import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStructure
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryEmptyExamples

/-! # A variable source sort mapping to a fixed target sort

Construction 7.5 adds a map symbol for each nonfixed source sort even when
its quotient-theory image is a fixed target sort. The actual fixed-theory
arrow below collapses two source sorts to the single target sort. Independent
source and target structures supply Bool × Bool and Bool, and the added map
reads their first projection into the single shared fixed carrier.

## Implementation notes

The existing one-sort primitive-free signature is the common fixed vocabulary.
The complete typed-name triangle is proved before forming the quotient arrow.
The original endpoint fixed reducts and both positions of the added arity are
checked explicitly, so no preservation premise is imposed on the raw maps.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedFixedTargetExamples

open CategoryTheory LiteralMixed

/-- Two original sorts with no primitive symbols; false will be the fixed sort. -/
def sourceSignature : Signature where
  SortType := Bool
  Total := PEmpty
  totalArity := fun x => PEmpty.elim x
  Rel := PEmpty
  relInputs := fun x => PEmpty.elim x
  Partial := PEmpty
  partialArity := fun x => PEmpty.elim x
  Quantity := PEmpty
  quantityArity := fun x => PEmpty.elim x

/-- The entire one-sort fixed vocabulary is included at the false source sort. -/
def sourceNames : Subsignature NameOnlyFullExamples.emptyCarrierSignature sourceSignature :=
  ⟨{ onSort := fun _ => false
     onTotal := fun x => PEmpty.elim x
     onRel := fun x => PEmpty.elim x
     onPartial := fun x => PEmpty.elim x
     onQuantity := fun x => PEmpty.elim x
     totalArity := fun x => PEmpty.elim x
     relInputs := fun x => PEmpty.elim x
     partialArity := fun x => PEmpty.elim x
     quantityArity := fun x => PEmpty.elim x }, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _; cases a; cases b; rfl
    · intro a; exact PEmpty.elim a
    · intro a; exact PEmpty.elim a
    · intro a; exact PEmpty.elim a
    · intro a; exact PEmpty.elim a⟩

/-- The source theory retains its variable true sort independently of the fixed false sort. -/
def sourceTheory : ClosedFixedTheory NameOnlyFullExamples.emptyCarrierSignature :=
  ⟨sourceSignature.emptyTheory, sourceNames⟩

/-- The existing one-sort target fixes its whole vocabulary. -/
def targetTheory : ClosedFixedTheory NameOnlyFullExamples.emptyCarrierSignature :=
  ClosedFixedTheoryEmptyExamples.emptyCarrierTheory

/-- A literal name map sending both original source sorts to the one fixed target sort. -/
def collapse : SignatureNames sourceSignature NameOnlyFullExamples.emptyCarrierSignature where
  onSort _ := ()
  onTotal := fun x => PEmpty.elim x
  onRel := fun x => PEmpty.elim x
  onPartial := fun x => PEmpty.elim x
  onQuantity := fun x => PEmpty.elim x
  totalArity := fun x => PEmpty.elim x
  relInputs := fun x => PEmpty.elim x
  partialArity := fun x => PEmpty.elim x
  quantityArity := fun x => PEmpty.elim x

/-- Complete typed names are determined by their five original name functions. -/
private theorem names_ext {S T : Signature} (a b : SignatureNames S T)
    (hs : a.onSort = b.onSort) (ht : a.onTotal = b.onTotal)
    (hr : a.onRel = b.onRel) (hp : a.onPartial = b.onPartial)
    (hq : a.onQuantity = b.onQuantity) : a = b := by
  cases a
  cases b
  cases hs
  cases ht
  cases hr
  cases hp
  cases hq
  rfl

/-- Every name of the fixed vocabulary, with its complete arity data, commutes literally. -/
theorem collapse_fixed_names : collapse.comp sourceNames.val = targetTheory.names.val := by
  apply names_ext
  · funext s; cases s; rfl
  · funext n; exact PEmpty.elim n
  · funext n; exact PEmpty.elim n
  · funext n; exact PEmpty.elim n
  · funext n; exact PEmpty.elim n

/-- The literal fixed triangle descends to the actual quotient theory category. -/
theorem collapse_triangle :
    sourceTheory.names.val.ambientHom ≫ collapse.theoryHom = targetTheory.names.val.ambientHom := by
  change sourceNames.val.theoryHom ≫ collapse.theoryHom = targetTheory.names.val.theoryHom
  rw [← SignatureNames.theoryHom_comp, collapse_fixed_names]

/-- The actual fixed-theory morphism permits the variable source sort to have a fixed image. -/
def collapseArrow : sourceTheory ⟶ targetTheory :=
  ClosedFixedTheory.Hom.mk collapse.theoryHom collapse_triangle

/-- The true source sort is outside the complete fixed sort image. -/
def variableSort : VariableSort sourceTheory :=
  ⟨true, by
    rintro ⟨k, same⟩
    exact Bool.noConfusion same⟩

/-- The actual quotient arrow sends this variable sort to the original fixed target sort. -/
theorem variable_sort_image :
    Theory.sortMap (ClosedFixedTheory.Hom.theoryHom collapseArrow) variableSort.val = () := rfl

/-- In the actual mixed signature the map output is the one literal shared fixed sort. -/
theorem variable_target_shared :
    rightSort sourceTheory targetTheory
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom collapseArrow) variableSort.val) =
      sharedSort sourceTheory targetTheory () := by
  rw [variable_sort_image]
  exact SharedPrimitiveNames.right_fixed _ _ targetTheory.names.property.1 ()

/-- Both the variable input position and its shared fixed output are retained in the actual arity. -/
theorem added_map_arity :
    (signature sourceTheory targetTheory collapseArrow).totalArity (.inr variableSort) =
      ⟨[leftSort sourceTheory targetTheory true], sharedSort sourceTheory targetTheory ()⟩ := by
  rw [map_symbol_arity, variable_target_shared]
  rfl

/-- The original source has Bool on its fixed sort and an independent two-coordinate variable carrier. -/
def sourceCarrier : Bool → Type
  | false => Bool
  | true => Bool × Bool

/-- Independently supplied source structure with no primitive interpretations to choose. -/
def sourceStructure : Structure sourceSignature where
  carrier := sourceCarrier
  total := fun x => PEmpty.elim x
  relation := fun x => PEmpty.elim x
  partialDomain := fun x => PEmpty.elim x
  partialValue := fun x => PEmpty.elim x
  quantity := fun x => PEmpty.elim x

/-- The complete original source fixed reduct is the independently specified Bool structure. -/
theorem source_fixed :
    sourceNames.val.restrict sourceStructure = ClosedFixedTheoryEmptyExamples.boolStructure := by
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext k; exact PEmpty.elim k
  · funext k; exact PEmpty.elim k
  · funext k; exact PEmpty.elim k
  · exact Function.hfunext (by rfl) (fun k _ _ => PEmpty.elim k)
  · funext k; exact PEmpty.elim k

/-- The independently supplied target has that same complete fixed reduct. -/
theorem target_fixed :
    targetTheory.names.val.restrict ClosedFixedTheoryEmptyExamples.boolStructure =
      ClosedFixedTheoryEmptyExamples.boolStructure :=
  SignatureNames.restrict_identity _

/-- The actual source fixed model uses the independent two-coordinate source structure. -/
def source : sourceTheory.fixedModels ClosedFixedTheoryEmptyExamples.boolStructure :=
  ⟨sourceStructure.emptyModel, source_fixed⟩

/-- The actual target fixed model uses the original Bool structure with its whole vocabulary fixed. -/
def target : targetTheory.fixedModels ClosedFixedTheoryEmptyExamples.boolStructure :=
  ⟨ClosedFixedTheoryEmptyExamples.boolModel, target_fixed⟩

/-- Original raw carrier data uses identity at false and first projection at true. -/
def projection : (s : Bool) → sourceCarrier s → Bool
  | false => id
  | true => Prod.fst

/-- A raw map family into fixed target carriers exists without a nonfixed-target restriction. -/
def rawH : VariableMaps collapseArrow ClosedFixedTheoryEmptyExamples.boolStructure source target :=
  fun s => projection s.val

/-- The literal actual mixed structure is assembled from these independently supplied endpoints. -/
def mixed : Structure (signature sourceTheory targetTheory collapseArrow) :=
  assembleStructure collapseArrow ClosedFixedTheoryEmptyExamples.boolStructure source target rawH

/-- An actual unary mixed tuple transports the original two-coordinate input. -/
def input (x : Bool × Bool) :
    Assignment (carrier ClosedFixedTheoryEmptyExamples.boolStructure source target)
      [leftSort sourceTheory targetTheory variableSort.val] :=
  Assignment.cons
    (cast (left_carrier ClosedFixedTheoryEmptyExamples.boolStructure source target variableSort.val).symm x)
    Assignment.empty

/-- Reading the actual added symbol in its original fixed target carrier gives first projection. -/
theorem mixed_map_readout (x : Bool × Bool) :
    cast (right_carrier ClosedFixedTheoryEmptyExamples.boolStructure source target
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom collapseArrow) variableSort.val))
      (mixed.total (.inr variableSort) (input x)) = x.1 := by
  unfold mixed
  rw [assembleStructure_map_readout]
  change projection true
    (cast (left_carrier ClosedFixedTheoryEmptyExamples.boolStructure source target variableSort.val)
      (cast (left_carrier ClosedFixedTheoryEmptyExamples.boolStructure source target variableSort.val).symm x)) = x.1
  simp only [cast_cast, cast_eq]
  rfl

end SHIGURE.SemanticChanges.LiteralMixedFixedTargetExamples
