import Formal.SHIGURE.Part3.SemanticChanges.LedgerNativeExample
import Formal.SHIGURE.Part3.SemanticChanges.SetComparisonSyntax
import Formal.SHIGURE.Part3.SemanticChanges.NamedFixedRealizationFamily
import Formal.SHIGURE.Part3.SemanticChanges.ReindexedComparisonInterpretation
import Formal.SHIGURE.Part2.Realizations.Examples

/-! # Concrete tests for the primitive comparison equations

Example 7.3 supplies independent rational split and atomic models with a common
scalar sort. Varying the value assigned to the single new state-map symbol
tests the written Laws of Construction 7.5 and the literal recovery of symbols.
A separate zero semantic map tests the fixed-reference condition. For the
tensor realization the same checks use the actual nonzero designated point
of the integer module from Part II.

## Implementation notes

The scalar name is glued once. Only the state sort has a new symbol. The atomic
endpoint is the original model of the target theory, while semantic maps land
in its interpretation pullback. The raw structures are obtained by the general
amalgamation theorem, so both assignments can be tested before imposing Laws.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.ComparisonPredicateExamples

noncomputable section

open Ledger

/-- An alphabet of sorts with no primitive declarations, used for the named inclusions. -/
private def sortsOnly (S : Type) : Signature where
  SortType := S
  Total := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- Assign the names of a sort-only subsignature to an endpoint vocabulary. -/
private def sortNames {S : Type} (T : Signature) (f : S → T.SortType) :
    SignatureNames (sortsOnly S) T where
  onSort := f
  onTotal o := nomatch o
  onRel r := nomatch r
  onPartial p := nomatch p
  onQuantity q := nomatch q
  totalArity o := nomatch o
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The source and target scalar names of the split-to-atomic rational ledger. -/
def ledgerShared : SharedSignature (nativeSplitTheory ℚ).signature (nativeAtomicTheory ℚ).signature :=
  ⟨nativeScalarSignature ℚ, (nativeScalarInclusion ℚ).val,
    sortNames (nativeAtomicSignature ℚ) (fun _ : NativeScalarSort ℚ => .scalar)⟩

/-- Both scalar embeddings are genuine inclusions. -/
theorem ledgerShared_closed : ledgerShared.IsSubsignature := by
  refine ⟨(nativeScalarInclusion ℚ).property, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ ⟨⟩ _
    rfl
  all_goals intro i; exact nomatch i

/-- The native translation of Example 7.3 fixes the shared scalar name. -/
theorem ledgerShared_compatible : ledgerShared.FixesSorts (nativeInterpretation ℚ).onSort :=
  fun _ => rfl

/-- Sending the scalar to the state sort violates the common-name condition. -/
theorem ledgerShared_rejects_state : ¬ ledgerShared.FixesSorts (fun _ => NativeSort.state) := by
  intro h
  have bad : NativeSort.state (R := ℚ) = .scalar := h .scalar
  cases bad

/-- With the same endpoint vocabularies, identifying two names only on the
right precludes a shared subsignature. -/
def collapsedLedgerNames : SharedSignature (nativeSplitTheory ℚ).signature (nativeAtomicTheory ℚ).signature :=
  ⟨sortsOnly (NativeSort ℚ), sortNames _ id, sortNames _ (fun _ => .scalar)⟩

/-- The state and scalar collapse at the right endpoint of the invalid naming. -/
theorem collapsedLedgerNames_not_closed : ¬ collapsedLedgerNames.IsSubsignature := by
  intro h
  have bad : NativeSort.state (R := ℚ) = .scalar := h.2.1 (a₁ := .state) (a₂ := .scalar) rfl
  cases bad

/-- The split endpoint has independent state and fixed scalar coordinates. -/
abbrev splitEndpoint : FixedSource (closed := ledgerShared_closed) (data := nativeScalarData ℚ) ledgerShared :=
  nativeFixedSplit ℚ 1 1

/-- The independent atomic endpoint uses its own target vocabulary and the
same scalar reduct as the split model. -/
def atomicEndpoint : FixedTarget (closed := ledgerShared_closed) (data := nativeScalarData ℚ) ledgerShared where
  model := nativeAtomicModel ℚ
  fixed := by
    let A := ledgerShared.right.restrict (nativeAtomicModel ℚ).obj
    let B := nativeScalarData ℚ
    have hd : A.partialDomain = B.partialDomain := funext fun i => nomatch i
    exact Structure.ext rfl (heq_of_eq (funext fun i => nomatch i))
      (heq_of_eq (funext fun i => nomatch i)) (heq_of_eq hd)
      (Structure.partialValue_heq hd _ _ (fun i => nomatch i))
      (heq_of_eq (funext fun i => nomatch i))

/-- Values of the actual added symbols for these independent endpoints. -/
abbrev LedgerSymbols := NativeSymbolValues ledgerShared (nativeInterpretation ℚ) splitEndpoint atomicEndpoint

/-- The added state-map symbol takes the sum of the two split balances. -/
def sumSymbols : LedgerSymbols := fun s => (Ledger.nativeStateMap ℚ 1 1).onSort s.val

/-- The alternative symbol sends every split balance to zero. -/
def zeroSymbols : LedgerSymbols := fun _ _ => (0 : ℚ)

/-- Reconstruct the fixed scalar identity and the variable state component. -/
abbrev ledgerValues (H : LedgerSymbols) :=
  SemanticChanges.nativeStateMap ledgerShared (nativeInterpretation ℚ) ledgerShared_compatible
    splitEndpoint atomicEndpoint H

/-- The state is outside the image of the fixed scalar inclusion. -/
private theorem state_variable : NativeSort.state (R := ℚ) ∉ Set.range ledgerShared.left.onSort := by
  rintro ⟨⟨⟩, h⟩
  cases h

/-- The scalar has a shared name. -/
private theorem scalar_fixed : NativeSort.scalar (R := ℚ) ∈ Set.range ledgerShared.left.onSort := ⟨.scalar, rfl⟩

/-- Reconstructing the positive example gives the native map on both sorts. -/
private theorem sum_values : ledgerValues sumSymbols = (Ledger.nativeStateMap ℚ 1 1).onSort := by
  funext s x
  cases s with
  | state => simp only [ledgerValues, SemanticChanges.nativeStateMap, dif_neg state_variable]; rfl
  | scalar => simp only [ledgerValues, SemanticChanges.nativeStateMap, dif_pos scalar_fixed]; rfl

/-- Reconstructing a zero state symbol still fixes all scalar inputs and outputs. -/
private theorem zero_state_value (x : ℚ × ℚ) : ledgerValues zeroSymbols .state x = (0 : ℚ) := by
  simp only [ledgerValues, SemanticChanges.nativeStateMap, dif_neg state_variable]
  rfl

/-- The shared scalar component is the identity for either choice of variable symbol. -/
private theorem fixed_scalar_value (H : LedgerSymbols) (a : ℚ) :
    ledgerValues H .scalar a = a := by
  simp only [ledgerValues, SemanticChanges.nativeStateMap, dif_pos scalar_fixed]
  rfl

/-- On the same split and atomic models, exactly the proposed sum passes
the comparison equations among these two candidates. The read at (1,0)
distinguishes the zero state map from it. -/
theorem ledger_equations_detect_read :
    SetComparisonEquations (nativeInterpretation ℚ) splitEndpoint.model atomicEndpoint.model
      (ledgerValues sumSymbols) ∧
    ¬ SetComparisonEquations (nativeInterpretation ℚ) splitEndpoint.model atomicEndpoint.model
      (ledgerValues zeroSymbols) := by
  constructor
  · rw [sum_values]
    exact (setMixedOfHom (nativeInterpretation ℚ) _ _ (nativeModelHom ℚ 1 1)).property
  · intro h
    let m := setMixedReadout (nativeInterpretation ℚ) splitEndpoint.model atomicEndpoint.model
      ⟨ledgerValues zeroSymbols, h⟩
    let xs : Assignment splitEndpoint.model.obj.carrier [.state] :=
      Assignment.cons ((1, 0) : ℚ × ℚ) Assignment.empty
    have w := m.hom.quantity_comm .read xs
    change ledgerValues zeroSymbols .scalar (1 + 0) =
      ((nativeInterpretation ℚ).pullbackModel atomicEndpoint.model).obj.quantity .read
        (xs.map (ledgerValues zeroSymbols)) at w
    have tuple : xs.map (ledgerValues zeroSymbols) =
        Assignment.cons (0 : ℚ) Assignment.empty := by
      exact (Assignment.map_cons _ _ _).trans (congrArg₂ Assignment.cons
        (zero_state_value (1, 0)) (Assignment.map_empty _))
    rw [tuple, fixed_scalar_value, add_zero] at w
    have hw := (nativeModelHom ℚ 1 1).hom.quantity_comm .read
      (Assignment.cons ((0, 0) : ℚ × ℚ) Assignment.empty)
    rw [Assignment.map_cons, Assignment.map_empty] at hw
    change (0 : ℚ) + 0 = ((nativeInterpretation ℚ).pullbackModel atomicEndpoint.model).obj.quantity
      .read (Assignment.cons ((0 : ℚ) + 0) Assignment.empty) at hw
    rw [add_zero] at hw
    exact one_ne_zero (α := ℚ) (w.trans hw.symm)

/-- The written theory admits the raw structure interpreting the sum. The
same raw structure cannot recover the zero state symbol at (1,0). -/
theorem ledger_raw_recovery_distinguishes_maps :
    ∃ M, (ledgerShared.comparisonTheory (nativeInterpretation ℚ) ledgerShared_compatible).Holds M ∧
      RecoversNativeSymbols ledgerShared (nativeInterpretation ℚ) splitEndpoint atomicEndpoint sumSymbols M ∧
      ¬ RecoversNativeSymbols ledgerShared (nativeInterpretation ℚ) splitEndpoint atomicEndpoint zeroSymbols M := by
  obtain ⟨M, good⟩ := nativeComparison_amalgamation ledgerShared (nativeInterpretation ℚ)
    splitEndpoint atomicEndpoint sumSymbols
  have laws := (nativeComparison_preservation_iff ledgerShared (nativeInterpretation ℚ) ledgerShared_compatible
    splitEndpoint atomicEndpoint sumSymbols M good).mpr ledger_equations_detect_read.1
  refine ⟨M, ?_, good, ?_⟩
  · rintro (l | l | n)
    · exact nomatch l
    · exact nomatch l
    · exact laws n
  · rintro ⟨hl, hr, wrong⟩
    obtain ⟨gl, gr, right⟩ := good
    let s : ledgerShared.VariableSort := ⟨.state, state_variable⟩
    have clash := (right s (1, 0)).symm.trans (wrong s (1, 0))
    change (1 : ℚ) + 0 = 0 at clash
    exact one_ne_zero (α := ℚ) ((add_zero (1 : ℚ)).symm.trans clash)

/-- The zero assignment has its own raw amalgamation. Its written comparison
theory fails because the reconstructed state family violates the read equation. -/
theorem ledger_raw_zero_fails_laws :
    ∃ M, RecoversNativeSymbols ledgerShared (nativeInterpretation ℚ) splitEndpoint atomicEndpoint zeroSymbols M ∧
      ¬ (ledgerShared.comparisonTheory (nativeInterpretation ℚ) ledgerShared_compatible).Holds M := by
  obtain ⟨M, recovered⟩ := nativeComparison_amalgamation ledgerShared (nativeInterpretation ℚ)
    splitEndpoint atomicEndpoint zeroSymbols
  refine ⟨M, recovered, fun laws => ledger_equations_detect_read.2 ?_⟩
  exact (nativeComparison_preservation_iff ledgerShared (nativeInterpretation ℚ) ledgerShared_compatible
    splitEndpoint atomicEndpoint zeroSymbols M recovered).mp (fun n => laws (.inr (.inr n)))

/-- Zeroing both coordinates preserves atomic addition and the read operation. -/
def atomicZero : atomicEndpoint.model ⟶ atomicEndpoint.model :=
  ObjectProperty.homMk
    { onSort := fun _ _ => (0 : ℚ)
      total_comm := by intro f xs; cases f; change (0 : ℚ) = 0 + 0; simp
      relation_mem := fun r => nomatch r
      partial_mem := fun p => nomatch p
      partial_comm := fun p => nomatch p
      quantity_comm := fun _ _ => rfl }

/-- Compose the genuine sum projection with the pulled-back zero endomorphism.
Both state and scalar are sent to zero. -/
def zeroSemanticHom : splitEndpoint.model ⟶ (nativeInterpretation ℚ).pullbackModel atomicEndpoint.model :=
  nativeModelHom ℚ 1 1 ≫ (nativeInterpretation ℚ).pullback.map atomicZero

/-- The positive example fixes the shared scalar, while the equally semantic
all-zero map moves the fixed element 1. -/
theorem ledger_semantic_map_can_move_scalar :
    NativeHomFixes ledgerShared (nativeInterpretation ℚ) ledgerShared_compatible
      splitEndpoint atomicEndpoint (nativeModelHom ℚ 1 1) ∧
    ¬ NativeHomFixes ledgerShared (nativeInterpretation ℚ) ledgerShared_compatible
      splitEndpoint atomicEndpoint zeroSemanticHom := by
  constructor
  · rintro s ⟨i, rfl⟩ x
    cases i
    rfl
  · intro h
    exact zero_ne_one (α := ℚ) (h .scalar scalar_fixed (1 : ℚ))

/-- The coefficient and index categories each have one object. -/
private abbrev One := Discrete Unit

/-- The unique index where the rational atomic model is prescribed. -/
private abbrev pt : One := ⟨()⟩

/-- The family of set realizations on the one coefficient. -/
abbrev ledgerFamily := setCoefficientFamily One

/-- The common atomic theory is included by its identity at the named index. -/
abbrev atomicDiagram : One ⥤ Under (nativeAtomicTheory ℚ) :=
  (Functor.const One).obj (Under.mk (𝟙 (nativeAtomicTheory ℚ)))

/-- The one-object coefficient cone specifies its unique comparison. -/
private def coefficientCone : (Functor.const One).obj pt ⟶ 𝟭 One where
  app b := eqToHom (by obtain ⟨⟨⟩⟩ := b; rfl)
  naturality _ _ _ := Subsingleton.elim _ _

/-- The reference realization is the rational atomic model at the unique coefficient. -/
def atomicReference : NamedFixed.Reference ledgerFamily (nativeAtomicTheory ℚ) :=
  NamedFixed.referenceFromBase ledgerFamily (nativeAtomicTheory ℚ) pt atomicEndpoint.model coefficientCone

/-- The actual identification of the atomic model with its reference uses
the unit isomorphism of the Part I theory action. -/
def namedAtomic : NamedFixed.Model ledgerFamily atomicDiagram atomicReference pt pt where
  model := atomicEndpoint.model
  fixed := (eqToIso (Theory.modelPullback_id (nativeAtomicTheory ℚ))).app atomicEndpoint.model

/-- The identity fixes the named reference. Zero is still an atomic model
endomorphism, but fails its reference square at scalar 1. -/
theorem named_fixed_detects_zero :
    NamedFixed.Fixes ledgerFamily atomicDiagram atomicReference namedAtomic namedAtomic (𝟙 namedAtomic.model) ∧
    ¬ NamedFixed.Fixes ledgerFamily atomicDiagram atomicReference namedAtomic namedAtomic atomicZero := by
  refine ⟨by simp [NamedFixed.Fixes], fun h => ?_⟩
  let e := eqToIso (Theory.modelPullback_id (nativeAtomicTheory ℚ))
  change (Theory.modelPullback (𝟙 _)).map atomicZero ≫ e.hom.app atomicEndpoint.model =
    e.hom.app atomicEndpoint.model at h
  rw [e.hom.naturality] at h
  have hz : atomicZero = 𝟙 atomicEndpoint.model :=
    (cancel_epi (e.hom.app atomicEndpoint.model)).mp (h.trans (Category.comp_id _).symm)
  exact zero_ne_one (α := ℚ) (congrArg (fun f : atomicEndpoint.model ⟶ atomicEndpoint.model =>
    f.hom.onSort NativeSort.scalar (1 : ℚ)) hz)

open RealizationExamples

/-- The Part II integer pointed-module rule has two total marks and no partial symbols. -/
abbrev pointedRule := tensorStructureRule ℤ pointedSignature
  ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩

/-- Both independently named marks pick the element 1 of the integer module. -/
abbrev pointedEndpoint : pointedRule.Category :=
  pointedStructure (ModuleCat.of ℤ ℤ) (fun _ => 1)

/-- With no shared sort every carrier map is an actual declared symbol. -/
def pointedShared : SharedSignature pointedSignature pointedSignature :=
  ⟨sortsOnly Empty, sortNames _ Empty.elim, sortNames _ Empty.elim⟩

/-- The shared-carrier equality holds for these endpoints by the empty shared signature. -/
theorem pointed_fixed_agreement : FixedCarrierAgreement pointedRule (𝟭 _) pointedShared :=
  fun _ _ _ ⟨s, _⟩ => nomatch s

/-- Identity theory pullback identifies each integer-module carrier with itself. -/
theorem pointed_carrier_identification : PullbackCarrierIdentification pointedRule pointedRule (𝟭 _) id :=
  fun _ _ => rfl

/-- One endomorphism assigned to the single carrier symbol in Construction 7.5. -/
abbrev pointedSymbols (f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :
    ComparisonSymbolData pointedRule (𝟭 _) pointedShared := ⟨pointedEndpoint, pointedEndpoint, fun _ => f⟩

/-- The same symbol assigned in the actual target carrier of the reindexed presentation. -/
abbrev pointedReindexed (f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :
    ReindexedSymbolData pointedRule pointedRule id pointedShared :=
  ⟨pointedEndpoint, pointedEndpoint, fun _ => f⟩

/-- With no fixed names both readings recover precisely the specified endomorphism. -/
private theorem pointed_maps (f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :
    comparisonCarrierMap pointedRule (𝟭 _) pointedShared pointed_fixed_agreement (pointedSymbols f) =
      (fun _ => f) ∧
    reindexedCarrierMap pointedRule pointedRule (𝟭 _) id pointedShared pointed_carrier_identification
      pointed_fixed_agreement (pointedReindexed f) = (fun _ => f) := by
  have free (s : pointedSignature.SortType) : s ∉ Set.range pointedShared.left.onSort := by
    rintro ⟨a, _⟩
    exact nomatch a
  constructor
  · funext s
    exact comparisonCarrierMap_variable pointedRule (𝟭 _) pointedShared pointed_fixed_agreement
      (pointedSymbols f) ⟨s, free s⟩
  · funext s
    exact (reindexedCarrierMap_variable pointedRule pointedRule (𝟭 _) id pointedShared
      pointed_carrier_identification pointed_fixed_agreement (pointedReindexed f) ⟨s, free s⟩).trans (Category.comp_id f)

/-- Both forms of the written comparison equations evaluate the very same mixed map
on the integer module with point 1. -/
theorem pointed_equations_iff_mixed (f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :
    (SatisfiesComparison pointedRule (𝟭 _) pointedShared pointed_fixed_agreement (pointedSymbols f) ↔
      IsMixed pointedRule (𝟭 _) ⟨pointedEndpoint, pointedEndpoint, fun _ => f⟩) ∧
    (ReindexedComparisonEquations pointedRule pointedRule (𝟭 _) id pointedShared
      pointed_carrier_identification pointed_fixed_agreement (pointedReindexed f) ↔
      IsMixed pointedRule (𝟭 _) ⟨pointedEndpoint, pointedEndpoint, fun _ => f⟩) := by
  constructor
  · rw [satisfiesComparison_iff_preserves, (pointed_maps f).1]
    rfl
  · unfold ReindexedComparisonEquations
    rw [(pointed_maps f).2]
    rfl

/-- All three comparison predicates accept the identity. All three reject the
actual zero linear map because it sends the designated point 1 to 0. -/
theorem pointed_tensor_comparison_detects_zero :
    let test := fun (f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) =>
      IsMixed pointedRule (𝟭 _) ⟨pointedEndpoint, pointedEndpoint, fun _ => f⟩
    let written := fun f => SatisfiesComparison pointedRule (𝟭 _) pointedShared
      pointed_fixed_agreement (pointedSymbols f)
    let reindexed := fun f => ReindexedComparisonEquations pointedRule pointedRule (𝟭 _) id pointedShared
      pointed_carrier_identification pointed_fixed_agreement (pointedReindexed f)
    let z : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom 0
    (test (𝟙 _) ∧ written (𝟙 _) ∧ reindexed (𝟙 _)) ∧ (¬ test z) ∧ (¬ written z) ∧ (¬ reindexed z) := by
  dsimp only
  have good := pointedRule.preserves_id pointedEndpoint
  have bad := integer_zero_map_not_preserving_marks
  exact ⟨⟨good, (pointed_equations_iff_mixed _).1.mpr good, (pointed_equations_iff_mixed _).2.mpr good⟩,
    bad, fun h => bad ((pointed_equations_iff_mixed _).1.mp h),
    fun h => bad ((pointed_equations_iff_mixed _).2.mp h)⟩

end
end SHIGURE.SemanticChanges.ComparisonPredicateExamples
