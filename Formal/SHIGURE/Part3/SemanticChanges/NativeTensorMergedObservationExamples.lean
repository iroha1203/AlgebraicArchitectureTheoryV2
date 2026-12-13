import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorObservationNames
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorObservationExampleModel

/-! # A native tensor observation with distinct source sorts and one target sort -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample

open CategoryTheory TensorRealization NativeTensorObservation

/-- Use the rational identity algebra for the merged-sort test of the observation equation in
Construction 7.5. -/
private abbrev scalars := CommAlgCat.of ℚ ℚ

/-- State and output both become the unique target sort. -/
abbrev mergedSignature : Signature where
  SortType := Unit
  Total := Bool
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[()], ()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- The target presentation for Construction 7.5 has one sort and two unary operations over the
rationals, with no required Laws. -/
def mergedTheory : Presentation ℚ where
  signature := mergedSignature
  fullDomain := ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩
  LawName := Empty
  law := Empty.elim

/-- The example of Setup 7.1 maps both state and value to the single target sort and keeps the two
read names distinct. -/
def mergedNames : SignatureNames signature mergedSignature where
  onSort _ := ()
  onTotal := id
  onRel := Empty.elim
  onPartial := Empty.elim
  onQuantity := Empty.elim
  totalArity _ := rfl
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The distinct Boolean sort names have the same image, so this test of the observation equation in
Construction 7.5 uses a noninjective sort map. -/
theorem mergedNames_not_injective : ¬ Function.Injective mergedNames.onSort :=
  fun injective => Bool.noConfusion (@injective true false rfl)

/-- Keep the source names unchanged to isolate the effect of merging target sorts in Setup 7.1. -/
private abbrev sourceNames : SignatureNames signature theory.signature :=
  SignatureNames.identity signature

/-- The original permitted theory map merges the source state and fixed output names. -/
def mergingProgram : Interpretation theory mergedTheory where
  toSubstitution := Substitution.ofNames mergedNames
  lawProof l := nomatch l

/-- For the sixth equation of Construction 7.5, `comp_names_inner_total` identifies the translated
reads with the designated target reads and yields reflexive derivations. -/
def mergingComparison :
    ComparisonWitness (mergingProgram.comp (namesInterpretation sourceNames sourceNames))
      (namesInterpretation (Q := mergedTheory) sourceNames mergedNames) := by
  refine ⟨rfl, ?_, fun q => nomatch q⟩
  intro f
  have terms : (mergingProgram.comp (namesInterpretation sourceNames sourceNames)).total f =
      (namesInterpretation (Q := mergedTheory) sourceNames mergedNames).total f :=
    eq_of_heq (comp_names_inner_total mergingProgram.toSubstitution sourceNames f)
  change Derives mergedTheory ((mergingProgram.comp (namesInterpretation sourceNames sourceNames)).total f)
    ((namesInterpretation (Q := mergedTheory) sourceNames mergedNames).total f)
  rw [terms]
  exact ⟨.leaf .refl _, .refl _⟩

/-- The rational line serves as both state and value after the sort identification in Setup 7.1. -/
private abbrev mergedCarriers (_ : Unit) := ModuleCat.of ℚ ℚ
/-- Select the sole argument of the merged unary read to evaluate the identity observation in
Construction 7.5. -/
private def mergedPoint : TensorPosition ([()] : List Unit) := ⟨(), Var.here⟩

/-- The singleton input list reduces multilinearity of the merged read in Setup 7.1 to updates at
its sole position. -/
private theorem eq_mergedPoint (p : TensorPosition ([()] : List Unit)) : p = mergedPoint := by
  obtain ⟨_, v⟩ := p
  cases v with
  | here => rfl
  | there v => exact nomatch v

/-- On the merged rational line, identity and zero provide distinguishable choices for the
observation in Construction 7.5. -/
private def mergedOperation (o : Bool) : TensorOperation ℚ mergedCarriers ⟨[()], ()⟩ := by
  cases o with
  | false => exact 0
  | true =>
    exact {
      toFun := fun x => x mergedPoint
      map_update_add' := by
        intro _ x i a b
        have hi := eq_mergedPoint i
        subst i
        simp only [Function.update_self]
      map_update_smul' := by
        intro _ x i a b
        have hi := eq_mergedPoint i
        subst i
        simp only [Function.update_self] }

/-- The target model for the observation equation of Construction 7.5 interprets the two reads on
the rational line by the identity and zero maps. -/
def mergedModel : Models mergedTheory ℚ where
  obj := ⟨mergedCarriers, mergedOperation, fun q => nomatch q⟩
  property l := nomatch l

/-- Use the sort-merging pullback of Setup 7.1 to compare both source carriers with the single
target line. -/
private abbrev mergedPullback : Models theory ℚ :=
  (modelPullback mergingProgram scalars).obj mergedModel

/-- Since the interpretation uses names, Setup 7.1 evaluates each pulled-back read by restriction
along the merged names. -/
private theorem mergedPullback_structure : mergedPullback.obj = mergedModel.obj.restrict mergedNames := by
  change structurePullback ((Substitution.ofNames (k := ℚ) mergedNames).mapScalars
    (algebraMap ℚ ℚ)) mergedModel.obj = _
  rw [mapScalars_names, structurePullback_ofNames]

/-- For Construction 7.5, project the state onto its first coordinate and fix values despite the
shared target sort. -/
private def mergingMaps : ∀ s, model.obj.carrier s →ₗ[ℚ] mergedPullback.obj.carrier s
  | true => LinearMap.fst ℚ ℚ ℚ
  | false => LinearMap.id

/-- The actual horizontal H is first projection from the two-coordinate state and identity on the value. -/
def mergingNative : model ⟶ mergedPullback := ObjectProperty.homMk {
  onSort := mergingMaps
  preservesTotal := by
    intro o x
    have operations {U V : TensorStructure ℚ signature} (e : U = V) :
        HEq (U.total o) (V.total o) := by cases e; rfl
    have original : mergedPullback.obj.total o = (mergedModel.obj.restrict mergedNames).total o :=
      eq_of_heq (operations (U := mergedPullback.obj) (V := mergedModel.obj.restrict mergedNames)
        mergedPullback_structure)
    rw [original]
    let y : ∀ p : TensorPosition ([true] : List Bool), mergedModel.obj.carrier (mergedNames.onSort p.1) :=
      fun p => mergingMaps p.1 (x p)
    change mergingMaps false (model.obj.total o x) = (mergedModel.obj.restrict mergedNames).total o y
    refine Eq.trans ?_ ((mergedModel.obj.restrict_total_apply mergedNames o y).symm)
    change mergingMaps false (model.obj.total o x) = mergedModel.obj.total o
      (reindexedTensorArguments mergedNames.onSort mergedModel.obj.carrier
        (a := ⟨[true], false⟩) rfl y)
    rw [RealizationFamilies.reindexedTensorArguments_eq_reindex]
    cases o <;> rfl
  preservesQuantity := fun q => nomatch q }

/-- The absence of total operations and quantities makes carrier equality sufficient to identify the
fixed value reduct in Construction 7.5. -/
private theorem empty_operations_eq {A B : TensorStructure ℚ valueSignature}
    (carriers : A.carrier = B.carrier) : A = B := by
  cases A with
  | mk as atotal aquantity =>
    cases B with
    | mk bs btotal bquantity =>
      change as = bs at carriers
      subst bs
      have ht : atotal = btotal := funext fun o => nomatch o
      have hq : aquantity = bquantity := funext fun q => nomatch q
      cases ht
      cases hq
      rfl

/-- The original merged model with its fixed value, reused by proper context restriction. -/
def mergedFixed : FixedModels (P := theory) valueNames scalars valueData :=
  ⟨mergedPullback, empty_operations_eq rfl⟩

/-- Both endpoints use the same original fixed value module, so H induces its identity. -/
def mergingFixedMap : fixedModel ⟶ mergedFixed :=
  (NativeFixedReduct.homEquiv (fixedReduct (P := theory) valueNames scalars)
    fixedModel mergedFixed).symm ⟨mergingNative, by
      let F := fixedReduct (P := theory) valueNames scalars
      change F.map mergingNative ≫ eqToHom mergedFixed.property = eqToHom fixedModel.property
      apply TensorStructure.Hom.ext
      funext s
      let q := tensorCarrierAt (R := ℚ) (K := valueSignature) s
      change (q.map (F.map mergingNative ≫ eqToHom mergedFixed.property)).hom =
        (q.map (𝟙 valueData)).hom
      rw [q.map_comp, map_eqToHom_carrier, q.map_id]
      have carrierEq : q.obj (F.obj mergedFixed.val) = q.obj valueData := rfl
      rw [show congrArg q.obj mergedFixed.property = carrierEq from Subsingleton.elim _ _]
      change (q.map (F.map mergingNative) ≫ 𝟙 _).hom = _
      rw [Category.comp_id]
      cases s
      rfl⟩

/-- The actual original H and the actual merged designation give the sixth equation on every input. -/
theorem merged_observation_preserved (x : Input ((namesReduct sourceNames scalars).obj model) true) :
    transportedRead (observationNames_eq_of_pullback mergingProgram sourceNames mergedNames
      mergingComparison scalars (show mergedFixed.val = mergedPullback from rfl)) true
      (fixedObservationOutput (P := theory) (data := valueData) valueNames scalars mergedFixed
        (s := false) (r := ()) rfl)
      (fun p => mergingFixedMap.val.hom.onSort p.1 (x p)) =
    totalRead ((namesReduct sourceNames scalars).obj model) true
      (fixedObservationOutput (P := theory) (data := valueData) valueNames scalars fixedModel
        (s := false) (r := ()) rfl) x :=
  translatedObservationNames_map mergingProgram sourceNames mergedNames mergingComparison
    valueNames scalars (B := mergedModel) (show mergedFixed.val = mergedPullback from rfl)
    mergingFixedMap true (r := ()) rfl x

/-- Redirect both names to the zero operation to test the designated target read in Construction
7.5. -/
private def mergedSwappedNames : SignatureNames signature mergedSignature :=
  { mergedNames with onTotal := fun _ => false, totalArity := fun _ => rfl }

/-- Test vanishing on all inputs to distinguish the two merged observation reducts in Construction
7.5. -/
private def ZeroRead (M : TensorStructure ℚ signature) : Prop :=
  ∀ x : Input M true, M.total true x = 0

/-- Restriction along the altered names always selects zero, contradicting the original read at one
in Construction 7.5. -/
private theorem merged_zero : ZeroRead ((namesReduct (P := mergedTheory) mergedSwappedNames scalars).obj
    mergedModel) := by
  rw [namesReduct_native]
  intro x
  rw [TensorStructure.restrict_total_apply]
  rfl

/-- The original merged read takes one to one over the rationals, ruling out the altered designation
in Construction 7.5. -/
private theorem merged_nonzero :
    ¬ ZeroRead ((namesReduct (P := mergedTheory) mergedNames scalars).obj mergedModel) := by
  rw [namesReduct_native]
  intro zero
  let x : Input (mergedModel.obj.restrict mergedNames) true := fun _ => (1 : ℚ)
  have h := zero x
  rw [TensorStructure.restrict_total_apply] at h
  exact one_ne_zero (show (1 : ℚ) = 0 from h)

/-- Changing only the designated target to the zero read cannot certify the same original translation. -/
theorem merged_swapped_designation_rejected :
    ¬ Nonempty (ComparisonWitness (mergingProgram.comp (namesInterpretation sourceNames sourceNames))
      (namesInterpretation (Q := mergedTheory) sourceNames mergedSwappedNames)) := by
  rintro ⟨swapped⟩
  have original := observationNames_eq_of_pullback mergingProgram sourceNames mergedNames
    mergingComparison scalars (X := mergedPullback) (B := mergedModel) rfl
  have other := observationNames_eq_of_pullback mergingProgram sourceNames mergedSwappedNames
    swapped scalars (X := mergedPullback) (B := mergedModel) rfl
  exact merged_nonzero ((original.symm.trans other).symm ▸ merged_zero)

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample
