import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorMergedObservationExamples

/-! # A merged-sort tensor change with an original specified partial operation -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample

open CategoryTheory TensorRealization NativeTensorObservation

open SHIGURE.SemanticChanges.TensorTheory (ComparisonWitness comp_names_inner_total
  structurePullback_ofNames)

open SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample
  (mergedSignature mergedModel)

/-- Use the rational identity algebra in Setup 7.1 to compare the zero source domain with the full
target domain. -/
private abbrev scalars := CommAlgCat.of ℚ ℚ

/-- Add a unary partial map from state to value to test the two domain clauses of Construction 7.5
alongside both reads. -/
private abbrev sourceSignature : Signature :=
  { TensorTheory.TensorObservationExample.signature with Partial := Unit, partialArity := fun _ => ⟨[true], false⟩ }

/-- Give the merged sort a unary partial endomorphism so the translation in Setup 7.1 retains the
source arity. -/
private abbrev targetSignature : Signature :=
  { mergedSignature with Partial := Unit, partialArity := fun _ => ⟨[()], ()⟩ }

/-- The source presentation for Construction 7.5 adds a partial operation from state to value to the
two tensor reads over the rationals, with no required Laws. -/
def sourceTheory : Presentation ℚ := RawShared.presentation sourceSignature

/-- The target presentation for Construction 7.5 places the two reads and the partial operation on a
single sort, with no required Laws. -/
def targetTheory : Presentation ℚ := RawShared.presentation targetSignature

/-- Identity names retain all source declarations when checking the translated observation of
Construction 7.5. -/
private abbrev sourceNames : SignatureNames sourceSignature sourceTheory.signature :=
  SignatureNames.identity sourceSignature

/-- For the translation in Setup 7.1, identify the state and value sorts while retaining both read
names and the name of the declared partial operation. -/
def mergedNames : SignatureNames sourceSignature targetTheory.signature where
  onSort := TensorTheory.TensorObservationExample.mergedNames.onSort
  onTotal := TensorTheory.TensorObservationExample.mergedNames.onTotal
  onRel := Empty.elim
  onPartial := id
  onQuantity := Empty.elim
  totalArity := TensorTheory.TensorObservationExample.mergedNames.totalArity
  relInputs r := nomatch r
  partialArity _ := rfl
  quantityArity q := nomatch q

/-- The original map merges the state and fixed result sorts and sends the declared partial
operation to the target's declared partial operation. -/
def mergingProgram : Interpretation sourceTheory targetTheory := RawShared.namesInterpretation mergedNames

/-- Composition with identity names leaves each translated read unchanged, giving the derivations
needed for Construction 7.5. -/
private def mergingComparison :
    ComparisonWitness (mergingProgram.comp (RawShared.namesInterpretation sourceNames)).program
      (RawShared.namesInterpretation mergedNames).program := by
  refine ⟨rfl, ?_, fun q => nomatch q⟩
  intro f
  have terms : (mergingProgram.comp (RawShared.namesInterpretation sourceNames)).program.total f =
      (RawShared.namesInterpretation mergedNames).program.total f :=
    eq_of_heq (comp_names_inner_total mergingProgram.program.toSubstitution (RawShared.namesTotal sourceNames) f)
  change TensorTheory.Derives targetTheory.totalTheory
    ((mergingProgram.comp (RawShared.namesInterpretation sourceNames)).program.total f)
    ((RawShared.namesInterpretation mergedNames).program.total f)
  rw [terms]
  exact ⟨.leaf .refl _, .refl _⟩

/-- The source keeps the same two-coordinate state and has the zero input submodule as its declared domain. -/
def sourceModel : Models sourceTheory scalars where
  obj := {
    toTensorStructure := ⟨TensorTheory.TensorObservationExample.model.obj.carrier, TensorTheory.TensorObservationExample.model.obj.total, TensorTheory.TensorObservationExample.model.obj.quantity⟩
    rel := fun r => nomatch r
    dom := fun _ => ⊥
    partialValue := fun _ => 0 }
  property := ⟨fun _ => by
    refine universallyInjective_of_retraction _ 0 ?_
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (show x.val = 0 from x.property).symm, fun l => nomatch l⟩

/-- The target has one actual carrier, a full specified domain, and the unary read on that domain. -/
def targetModel : Models targetTheory scalars where
  obj := {
    toTensorStructure := ⟨mergedModel.obj.carrier, mergedModel.obj.total, mergedModel.obj.quantity⟩
    rel := fun r => nomatch r
    dom := fun _ => ⊤
    partialValue := fun _ =>
      (PiTensorProduct.lift (mergedModel.obj.total true)).comp (⊤ : Submodule ℚ _).subtype }
  property := ⟨fun _ => universallyInjective_of_retraction _ Submodule.topEquiv.symm.toLinearMap
    (LinearMap.ext fun x => Submodule.topEquiv.symm_apply_apply x), fun l => nomatch l⟩

/-- Pull back the one-sort target along the merging interpretation of Setup 7.1 to type the
specified state map. -/
private abbrev pulledModel : Models sourceTheory scalars := (pullback mergingProgram scalars).obj targetModel

/-- The translation by names in Setup 7.1 reduces the pulled-back total operations to restrictions
for the projection proof. -/
private theorem target_total :
    pulledModel.obj.toTensorStructure = targetModel.obj.toTensorStructure.restrict mergedNames := by
  change TensorTheory.structurePullback
    ((mergingProgram.substitution.mapScalars (algebraMap ℚ ℚ)).toSubstitution)
    targetModel.obj.toTensorStructure = _
  have named : mergingProgram.substitution.mapScalars (algebraMap ℚ ℚ) =
      RawShared.namesSubstitution (P := targetTheory) mergedNames ℚ :=
    RawShared.namesInterpretation_scalarSubstitution (P := targetTheory) mergedNames scalars
  exact (congrArg (fun t : SpecifiedDomainSubstitution ℚ sourceTheory.signature targetTheory.signature =>
      TensorTheory.structurePullback t.toSubstitution targetModel.obj.toTensorStructure) named).trans
    (structurePullback_ofNames mergedNames targetModel.obj.toTensorStructure)

/-- Use first projection on states and identity on values to preserve both total reads before
checking partiality in Construction 7.5. -/
private def firstProjection : sourceModel.obj.toTensorStructure ⟶ pulledModel.obj.toTensorStructure where
  onSort s := TensorTheory.TensorObservationExample.mergingNative.hom.onSort s
  preservesTotal o x := by
    have operations {A B : TensorStructure ℚ sourceTheory.signature} (e : A = B) :
        HEq (A.total o) (B.total o) := by cases e; rfl
    have total : pulledModel.obj.toTensorStructure.total o =
        (targetModel.obj.toTensorStructure.restrict mergedNames).total o :=
      eq_of_heq (operations (A := pulledModel.obj.toTensorStructure)
        (B := targetModel.obj.toTensorStructure.restrict mergedNames) target_total)
    rw [total]
    let T := targetModel.obj.toTensorStructure
    let f := TensorTheory.TensorObservationExample.mergingNative.hom.onSort
    let y : ∀ p : TensorPosition ([true] : List Bool), T.carrier (mergedNames.onSort p.1) :=
      fun p => f p.1 (x p)
    change f false (sourceModel.obj.total o x) = (T.restrict mergedNames).total o y
    refine Eq.trans ?_ ((T.restrict_total_apply mergedNames o y).symm)
    change f false (sourceModel.obj.total o x) = T.total o
      (reindexedTensorArguments mergedNames.onSort T.carrier (a := ⟨[true], false⟩) rfl y)
    rw [RealizationFamilies.reindexedTensorArguments_eq_reindex]
    cases o <;> rfl
  preservesQuantity q := nomatch q

/-- The bottom source domain reduces both partial preservation equations in Construction 7.5 to
linearity at zero. -/
private theorem domain_input_zero (p : sourceTheory.Partial) (x : sourceModel.obj.dom p) : x = 0 := by
  apply Subtype.ext
  exact (show x.val = 0 from x.property)

/-- The whole native diagram map preserves the original specified membership and partial value. -/
def mergingNative : sourceModel ⟶ pulledModel :=
  ObjectProperty.homMk (TensorDomainStructure.homOfLinearMaps firstProjection
    (fun r => nomatch r) (fun p x => by
      rw [domain_input_zero p x]
      simpa only [map_zero] using (pulledModel.obj.dom p).zero_mem)
    (fun p x => by
      rw [domain_input_zero p x]
      simp only [map_zero]))

/-- The unchanged native H carries the original declared domain inclusion and its value map. -/
theorem merged_partial_domain_and_value (p : sourceTheory.Partial) :
    ∃ d : sourceModel.obj.dom p →ₗ[ℚ] pulledModel.obj.dom p,
      (pulledModel.obj.dom p).subtype.comp d =
        (TensorDomainStructure.inputMap (TensorDomainStructure.forgetHom mergingNative.hom) _).comp
          (sourceModel.obj.dom p).subtype ∧
      (pulledModel.obj.partialValue p).comp d =
        ((TensorDomainStructure.forgetHom mergingNative.hom).onSort _).comp (sourceModel.obj.partialValue p) :=
  TensorDomainStructure.dom_factor mergingNative.hom p

/-- The fixed value subsignature of the original specified source model. -/
def valueNames : Subsignature TensorTheory.TensorObservationExample.valueSignature sourceTheory.signature :=
  ⟨{
    onSort := TensorTheory.TensorObservationExample.valueNames.val.onSort
    onTotal := Empty.elim, onRel := Empty.elim, onPartial := Empty.elim, onQuantity := Empty.elim
    totalArity o := nomatch o
    relInputs r := nomatch r
    partialArity p := nomatch p
    quantityArity q := nomatch q }, by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x y _
        exact Subsingleton.elim x y
      · intro o; exact nomatch o
      · intro r; exact nomatch r
      · intro p; exact nomatch p
      · intro q; exact nomatch q⟩

/-- The specified fixed value model read from the original source. -/
def valueData := (fixedReduct valueNames scalars).obj sourceModel

/-- Since the value signature has no operations or relations, carrier equality identifies the two
fixed diagrams of Construction 7.5. -/
private theorem value_eq {A B : TensorDomainStructure.Diagrams ℚ TensorTheory.TensorObservationExample.valueSignature}
    (carriers : A.carrier = B.carrier) : A = B := by
  cases A with
  | mk atensor arel adom aval =>
    cases B with
    | mk btensor brel bdom bval =>
      have ht : atensor = btensor := by
        cases atensor with
        | mk ac atotal aquantity =>
          cases btensor with
          | mk bc btotal bquantity =>
            change ac = bc at carriers
            subst bc
            have ho : atotal = btotal := funext fun o => nomatch o
            have hq : aquantity = bquantity := funext fun q => nomatch q
            cases ho
            cases hq
            rfl
      cases ht
      have hr : arel = brel := funext fun r => nomatch r
      have hd : adom = bdom := funext fun p => nomatch p
      cases hr
      cases hd
      have hv : aval = bval := funext fun p => nomatch p
      cases hv
      rfl

/-- The original source with its prescribed fixed value data. -/
def sourceFixed : FixedModels valueNames scalars valueData := ⟨sourceModel, rfl⟩

/-- The original merged target, viewed through the source interpretation and the same value data. -/
def targetFixed : FixedModels valueNames scalars valueData := ⟨pulledModel, value_eq rfl⟩

/-- The original native map over the common fixed value, with its specified partial structure. -/
def fixedMap : sourceFixed ⟶ targetFixed :=
  (NativeFixedReduct.homEquiv (fixedReduct valueNames scalars)
    sourceFixed targetFixed).symm ⟨mergingNative, by
      let F := fixedReduct valueNames scalars
      change F.map mergingNative ≫ eqToHom targetFixed.property = eqToHom sourceFixed.property
      apply TensorDomainStructure.hom_ext
      intro s
      let q := diagramCarrierAt (R := ℚ) (K := TensorTheory.TensorObservationExample.valueSignature) s
      change (q.map (F.map mergingNative ≫ eqToHom targetFixed.property)).hom =
        (q.map (𝟙 valueData)).hom
      rw [q.map_comp, map_eqToHom_carrier, q.map_id]
      have carrierEq : q.obj (F.obj targetFixed.val) = q.obj valueData := rfl
      rw [show congrArg q.obj targetFixed.property = carrierEq from Subsingleton.elim _ _]
      change (q.map (F.map mergingNative) ≫ 𝟙 _).hom = _
      rw [Category.comp_id]
      cases s
      rfl⟩

/-- The named native observation on the original merged target is preserved at every input,
with the original designated partial operation still present. -/
theorem merged_observation_preserved
    (x : Input ((RawShared.namesReduct sourceNames scalars).obj sourceModel).toTensorStructure true) :
    transportedRead (observationNames_eq_of_pullback mergingProgram sourceNames mergedNames
      mergingComparison (fun r => nomatch r) (fun _ => rfl) scalars
      (show targetFixed.val = (pullback mergingProgram scalars).obj targetModel from rfl)) true
      (fixedObservationOutput (P := sourceTheory) (data := valueData) valueNames scalars targetFixed
        (s := false) (r := ()) rfl)
      (fun p => (fixedMap.val.hom.val p.1).hom (x p)) =
    totalRead ((RawShared.namesReduct sourceNames scalars).obj sourceModel).toTensorStructure true
      (fixedObservationOutput (P := sourceTheory) (data := valueData) valueNames scalars sourceFixed
        (s := false) (r := ()) rfl) x :=
  translatedObservationNames_map mergingProgram sourceNames mergedNames mergingComparison
    (fun r => nomatch r) (fun _ => rfl) valueNames scalars (B := targetModel)
    (show targetFixed.val = pulledModel from rfl) fixedMap true (r := ()) rfl x

end SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample
