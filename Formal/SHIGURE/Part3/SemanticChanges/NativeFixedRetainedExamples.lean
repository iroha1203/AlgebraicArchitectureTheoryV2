import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.TensorPredicateExamples

/-! # Proper retained contexts with original shared-fixed models

The same original native model, its noninjective H and the original wrong-fixed H
are tested in the actual independent retained fixed rows and total categories.
The shared-preserving case keeps the entire original shared none/zero data while
dropping a variable sort. A separate two-sort preimage example records the more
general classifier without serving as shared-preserving completion evidence.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.RetainedProperFixture
open CategoryTheory Opposite TensorRealization

/-- The original integral coefficient algebra. -/
abbrev scalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ
/-- The existing two-sort signature, including its nullary primitive. -/
abbrev pairSignature : Signature.{0} := PredicateExamples.signature

/-- 同じ既存Bool signatureに整数係数と空Lawを付けるだけ。 -/
def pairTheory : Presentation ℤ where
  signature := pairSignature
  fullDomain := ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩
  LawName := Empty
  law := Empty.elim

/-- K2は元のnone/some falseと、noneに値を持つnullary zeroを共有する。 -/
def sharedNames : Subsignature pairSignature NativeGateExamples.signature := ⟨{
  onSort := fun (b : Bool) => match b with | false => none | true => some false
  onTotal := id
  onRel := Empty.elim
  onPartial := Empty.elim
  onQuantity := Empty.elim
  totalArity _ := rfl
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q }, by
    refine ⟨?_, Function.injective_id, ?_, ?_, ?_⟩
    · intro a b h
      cases a <;> cases b <;> first | rfl | cases h
    · intro a; exact nomatch a
    · intro a; exact nomatch a
    · intro a; exact nomatch a⟩

/-- 選択contextは元none/some trueを保持し、some falseを落とす。 -/
def contextNames : Subsignature pairSignature NativeGateExamples.signature := ⟨{
  onSort := fun (b : Bool) => match b with | false => none | true => some true
  onTotal := id
  onRel := Empty.elim
  onPartial := Empty.elim
  onQuantity := Empty.elim
  totalArity _ := rfl
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q }, by
    refine ⟨?_, Function.injective_id, ?_, ?_, ?_⟩
    · intro a b h
      cases a <;> cases b <;> first | rfl | cases h
    · intro a; exact nomatch a
    · intro a; exact nomatch a
    · intro a; exact nomatch a⟩

/-- The proper native declaration context drops precisely one original shared sort. -/
def properContext : Context NativeGateExamples.theory where
  selected := pairTheory
  names := contextNames
  lawName := Empty.elim
  injectiveLaw := fun {l _} _ => nomatch l
  law_eq l := nomatch l

/-- The full original context provides the explicit strictness comparison. -/
def fullContext : Context NativeGateExamples.theory where
  selected := NativeGateExamples.theory
  names := ⟨SignatureNames.identity _, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩
  lawName := id
  injectiveLaw := Function.injective_id
  law_eq l := nomatch l

/-- The fixed scalar carrier remains in the proper context. -/
theorem keeps_fixed_none : Declaration.sort none ∈ properContext.kept := ⟨false, rfl⟩
/-- The original variable carrier remains available for the noninjective H. -/
theorem keeps_variable_true : Declaration.sort (some true) ∈ properContext.kept := ⟨true, rfl⟩
/-- The nonempty original nullary primitive remains selected. -/
theorem keeps_zero : Declaration.total () ∈ properContext.kept := ⟨(), rfl⟩
/-- One original shared carrier is genuinely absent from the proper context. -/
theorem drops_shared_false : Declaration.sort (some false) ∉ properContext.kept := by
  rintro ⟨b, h⟩
  cases b <;> cases h

/-- Every retained declaration is one of the original full declarations. -/
theorem context_inside : properContext ≤ fullContext := by
  intro d _
  cases d with
  | sort s => exact ⟨s, rfl⟩
  | total f => exact ⟨f, rfl⟩
  | quantity q => exact nomatch q
  | law l => exact nomatch l

/-- The selected context is a genuine proper subcontext. -/
theorem context_proper : ¬ fullContext ≤ properContext := by
  intro h
  exact drops_shared_false (h (show Declaration.sort (some false) ∈ fullContext.kept from ⟨some false, rfl⟩))

/-- The existing empty-Law shared presentation on the original whole data. -/
abbrev sharedTheory := sharedPrimitiveTheory (P := NativeGateExamples.theory) (K := pairSignature) sharedNames
/-- The actual preimage context uses both original shared-name inputs. -/
abbrev retained := RetainedPointwise.rawSharedContext (K := sharedTheory) (P := NativeGateExamples.theory) (B := NativeGateExamples.theory)
  sharedNames sharedNames properContext

/-- 元共有falseだけが残る。元共有trueが消え、空共有へも全共有へも縮まない。 -/
def keptSharedSort : retained.selected.signature.SortType := ⟨false, keeps_fixed_none⟩

/-- The shared scalar survives the actual preimage. -/
theorem preimage_keeps_false : Declaration.sort false ∈ retained.kept := ⟨keptSharedSort, rfl⟩
/-- The second original shared carrier is genuinely absent from the preimage. -/
theorem preimage_drops_true : Declaration.sort true ∉ retained.kept := by
  rintro ⟨b, h⟩
  change b.val = true at h
  have present := b.property
  change Declaration.sort (sharedNames.val.onSort b.val) ∈ properContext.kept at present
  rw [h] at present
  exact drops_shared_false present

/-- The actual preimage retains a nonempty primitive family. -/
theorem preimage_keeps_zero : Declaration.total () ∈ retained.kept := by
  exact ⟨⟨(), keeps_zero⟩, rfl⟩

/-- The original whole shared data are read directly from the original native model. -/
abbrev originalData : TensorStructure scalars pairSignature :=
  (fixedReduct (P := NativeGateExamples.theory) sharedNames scalars).obj (NativeGateExamples.model scalars)

/-- The same original model is an object of the literal whole fixed fiber. -/
def originalObject : FixedModels (P := NativeGateExamples.theory) sharedNames scalars originalData :=
  ⟨NativeGateExamples.model scalars, rfl⟩

/-- 既nativeMap 1 0はK2上ではidentityで、some trueだけをcollapseする。 -/
theorem original_positive_fixes :
    NativeFixedReduct.Fixes (fixedReduct (P := NativeGateExamples.theory) sharedNames scalars)
      originalObject originalObject (NativeGateExamples.nativeMap scalars 1 0) := by
  change (fixedReduct (P := NativeGateExamples.theory) sharedNames scalars).map
    (NativeGateExamples.nativeMap scalars 1 0) ≫ 𝟙 _ = 𝟙 _
  rw [Category.comp_id]
  apply TensorStructure.Hom.ext
  funext s
  cases s with
  | false => rfl
  | true =>
    change (1 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ) = LinearMap.id
    exact one_smul ℤ _

/-- The same ambient primitive-preserving wrong H fails original whole fixedness. -/
theorem original_negative_fixes :
    ¬ NativeFixedReduct.Fixes (fixedReduct (P := NativeGateExamples.theory) sharedNames scalars)
      originalObject originalObject NativeGateExamples.wrongFixedMap := by
  intro fixed
  change (fixedReduct (P := NativeGateExamples.theory) sharedNames scalars).map
    NativeGateExamples.wrongFixedMap ≫ 𝟙 _ = 𝟙 _ at fixed
  rw [Category.comp_id] at fixed
  have value := congrArg (fun H => H.onSort false (1 : ℤ)) fixed
  change (2 : ℤ) * 1 = 1 at value
  norm_num at value

/-- The raw independently chosen noninvertible map enters the original fixed fiber. -/
def originalH : originalObject ⟶ originalObject :=
  (NativeFixedReduct.homEquiv (fixedReduct (P := NativeGateExamples.theory) sharedNames scalars)
    originalObject originalObject).symm ⟨NativeGateExamples.nativeMap scalars 1 0, original_positive_fixes⟩

/-- The original whole data are restricted to the actual preimage. -/
abbrev selectedData := RetainedPointwise.retainedData (K := sharedTheory) (P := NativeGateExamples.theory) sharedNames properContext scalars originalData
/-- The actual shared-name inclusion targets the proper selected presentation. -/
abbrev selectedNames := RetainedPointwise.retainedNames (K := sharedTheory) (P := NativeGateExamples.theory) sharedNames properContext

/-- 親のfull retained rowが受け取る実FixedModels型をそのまま使う。 -/
def selectedObject : RetainedPointwise.TargetFixedModels (K := sharedTheory) (P := NativeGateExamples.theory)
    sharedNames properContext scalars originalData :=
  (RetainedPointwise.retainedFixedModels (K := sharedTheory) (P := NativeGateExamples.theory) sharedNames properContext scalars originalData).obj originalObject

/-- The accepted pointwise consumer restricts the same original fixed H. -/
def selectedH : selectedObject ⟶ selectedObject :=
  (RetainedPointwise.retainedFixedModels (K := sharedTheory) (P := NativeGateExamples.theory) sharedNames properContext scalars originalData).map originalH

/-- The fiber H is exactly the independently chosen original raw map 1/0. -/
theorem original_H_native : originalH.val = NativeGateExamples.nativeMap scalars 1 0 := rfl

/-- The selected model is exactly the restriction of the same original native model. -/
theorem selected_object_native : selectedObject.val =
    (modelPullback properContext.inclusion scalars).obj (NativeGateExamples.model scalars) := rfl

/-- The actual retained H is the native restriction of that same original raw map. -/
theorem selected_H_native : selectedH.val =
    (modelPullback properContext.inclusion scalars).map (NativeGateExamples.nativeMap scalars 1 0) := rfl

/-- The original raw map 1/0 satisfies the actual whole retained fixed predicate. -/
theorem selected_positive_fixes :
    NativeFixedReduct.Fixes (fixedReduct (P := properContext.selected) selectedNames scalars)
      selectedObject selectedObject selectedH.val :=
  (NativeFixedReduct.fixes_iff _ selectedObject selectedObject selectedH.val).2 selectedH.property

/-- The retained variable component of the original H is zero. -/
theorem selected_H_zero (x : ℤ) : selectedH.val.hom.onSort true x = 0 := by
  change (0 : ℤ) • x = 0
  exact zero_smul _ _

/-- The actual retained native H is noninjective on its variable carrier. -/
theorem selected_H_noninjective : ¬ Function.Injective (selectedH.val.hom.onSort true) := by
  intro h
  exact Int.zero_ne_one (h ((selected_H_zero 0).trans (selected_H_zero 1).symm))

/-- 元のambient preserving wrong mapを、同じproper nativeモデルへ制限する。 -/
def selectedWrong : selectedObject.val ⟶ selectedObject.val :=
  (modelPullback properContext.inclusion scalars).map NativeGateExamples.wrongFixedMap

/-- The same raw wrong H is rejected by the actual retained whole fixedness test. -/
theorem selected_wrong_rejected :
    ¬ NativeFixedReduct.Fixes (fixedReduct (P := properContext.selected) selectedNames scalars)
      selectedObject selectedObject selectedWrong := by
  intro fixed
  have maps : (fixedReduct (P := properContext.selected) selectedNames scalars).map selectedWrong =
      𝟙 ((fixedReduct (P := properContext.selected) selectedNames scalars).obj selectedObject.val) := by
    apply (cancel_mono (eqToHom selectedObject.property)).1
    simpa only [NativeFixedReduct.Fixes, Category.id_comp] using fixed
  have value := congrArg (fun H => H.onSort keptSharedSort (1 : ℤ)) maps
  change (2 : ℤ) * 1 = 1 at value
  norm_num at value

/-- No actual fixed-fiber H reads as the original wrong native map. -/
theorem selected_wrong_has_no_fixed_H :
    ¬ ∃ H : selectedObject ⟶ selectedObject, H.val = selectedWrong := by
  rintro ⟨H, same⟩
  apply selected_wrong_rejected
  rw [← same]
  exact (NativeFixedReduct.fixes_iff _ selectedObject selectedObject H.val).2 H.property

/-! The actual factory below receives original representatives and raw trees.
The index is nonempty and each fiber remains the entire independent target fiber.
No completed functor square, effectivity or comparison is supplied as an input. -/

/-- The original representative uses the actual nullary primitive word. -/
def identityNameRepresentative : Interpretation NativeGateExamples.theory NativeGateExamples.theory where
  onSort := id
  total f := .total f
  quantity q := nomatch q
  lawProof l := nomatch l

/-- The original reflexive raw derivation retains its full primitive support. -/
private def constantRefl : Derives NativeGateExamples.theory
    (TensorExpression.total (R := ℤ) ()) (TensorExpression.total (R := ℤ) ()) :=
  ⟨.leaf .refl (equation (.total ()) (.total ())), .refl _⟩

/-- The original unit comparison keeps the same raw primitive derivation. -/
def unitWitness : ComparisonWitness identityNameRepresentative
    (Interpretation.identity NativeGateExamples.theory) where
  sorts := rfl
  total f := by cases f; exact constantRefl
  quantity q := nomatch q

/-- The original composition comparison keeps the same raw primitive derivation. -/
def compositionWitness : ComparisonWitness identityNameRepresentative
    (identityNameRepresentative.comp identityNameRepresentative) where
  sorts := rfl
  total f := by cases f; exact constantRefl
  quantity q := nomatch q

/-- The original nonempty identification data keep the same reflexive derivation. -/
def selfWitness : ComparisonWitness identityNameRepresentative identityNameRepresentative where
  sorts := rfl
  total f := by cases f; exact constantRefl
  quantity q := nomatch q

/-- The original raw shared comparison is the primitive reflexive derivation. -/
def sharedWitness : ComparisonWitness
    (identityNameRepresentative.comp (sharedNameInterpretation (P := NativeGateExamples.theory) (Q := NativeGateExamples.theory) sharedNames sharedNames))
    (sharedNameInterpretation (P := NativeGateExamples.theory) (Q := NativeGateExamples.theory) sharedNames sharedNames) where
  sorts := rfl
  total f := by cases f; exact constantRefl
  quantity q := nomatch q

/-- The selected proper context contains every declaration of the original proof tree. -/
private theorem constant_support : constantRefl.val.support ⊆ properContext.kept := by
  intro d hd
  cases d with
  | sort s =>
    have same : s = none := by
      simpa [constantRefl, ProofTree.support, lawSupport, equation, expressionSupport,
        shapeSorts, NativeGateExamples.theory, NativeGateExamples.signature] using hd
    subst s
    exact keeps_fixed_none
  | total f => exact ⟨f, rfl⟩
  | quantity q => exact nomatch q
  | law l => exact nomatch l

/-- The actual proper context supports the original representative. -/
private theorem representative_supported : Supported identityNameRepresentative properContext properContext where
  sorts s := ⟨s, rfl⟩
  total f := by
    cases f
    intro d hd
    exact constant_support (Or.inl hd)
  quantity q := nomatch q
  laws l := nomatch l

/-- The actual proper context supports its original unit derivation. -/
private theorem unit_supported : ComparisonSupported unitWitness properContext properContext where
  total f := by cases f; exact constant_support
  quantity q := nomatch q

/-- The actual proper context supports its original composition derivation. -/
private theorem composition_supported : ComparisonSupported compositionWitness properContext properContext where
  total f := by cases f; exact constant_support
  quantity q := nomatch q

/-- The actual proper context supports its original identification derivation. -/
private theorem self_supported : ComparisonSupported selfWitness properContext properContext where
  total f := by cases f; exact constant_support
  quantity q := nomatch q

/-- The original shared tree is supported from the actual shared preimage. -/
private theorem shared_supported : ComparisonSupported sharedWitness retained properContext where
  total f := by rcases f with ⟨f, hf⟩; cases f; exact constant_support
  quantity q := by
    rcases q with ⟨q, _⟩
    change Empty at q
    exact Empty.elim q

/-- The original singleton index is nonempty. -/
abbrev Index := Discrete Unit
/-- The original index object. -/
abbrev point : Index := ⟨()⟩

/-- The actual chosen family retains its original representative and proof trees. -/
def choices : ChosenInterpretations ℤ Index where
  presentation _ := NativeGateExamples.theory
  rep _ := identityNameRepresentative
  unit _ := unitWitness
  composition _ _ := compositionWitness

/-- The original primitive identification index is nonempty. -/
def identifications : ChosenIdentifications choices where
  Index := Unit
  source _ := point
  target _ := point
  left _ := identityNameRepresentative
  right _ := identityNameRepresentative
  witness _ := selfWitness

/-- The actual context family carries only original raw support proofs. -/
def contexts : ChosenContextFamily identifications :=
  ⟨fun _ => properContext,
    ⟨fun _ => representative_supported, fun _ => unit_supported, fun _ _ => composition_supported⟩,
    fun _ => ⟨representative_supported, representative_supported, self_supported⟩⟩

/-- Each original index retains the original whole shared-name inclusion. -/
def names (i : Index) : Subsignature pairSignature (choices.presentation i).signature := sharedNames

/-- Each original arrow carries the same original raw shared comparison. -/
def kept {i l : Index} (f : i ⟶ l) : ComparisonWitness
    ((choices.rep f).comp (sharedNameInterpretation (P := choices.presentation i) (Q := choices.presentation i) (names i) (names i)))
    (sharedNameInterpretation (P := choices.presentation i) (Q := choices.presentation l) (names i) (names l)) := sharedWitness

/-- Each original arrow uses the actual preimage support of that shared tree. -/
def trees {i l : Index} (f : i ⟶ l) : ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (P := choices.presentation i) (names i))
      (B := choices.presentation i) (P := choices.presentation i) (names i) (names i) (contexts.val i))
    (contexts.val l) := shared_supported

/-- The accepted row factory contains every independent retained fixed object and H. -/
abbrev fixedRow := FixedRetained.rows identifications contexts names kept trees scalars originalData
/-- The accepted total factory retains that entire independent fixed row. -/
abbrev fixedTotal := FixedRetained.Total identifications contexts names kept trees scalars originalData

/-- The actual retained fixed total contains the same original restricted model. -/
def totalObject : fixedTotal := ⟨point, selectedObject⟩

/-- The existing row unit identifies its original identity pullback. -/
private theorem rowIdentity : (fixedRow.map (𝟙 (op point))).toFunctor = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (fixedRow.map_id (op point))

/-- 同じproper fixed fiberの非単射Hを、既total構成のidentity-index edgeに載せる。 -/
def totalPositive : totalObject ⟶ totalObject :=
  ⟨𝟙 point, selectedH ≫ eqToHom (Functor.congr_obj rowIdentity selectedObject).symm⟩

/-- singletonの全actual total edgeを、既fixed rowのunitで元fixed Hへ読む。 -/
def readTotal (H : totalObject ⟶ totalObject) : selectedObject ⟶ selectedObject := by
  have baseIdentity : H.base = 𝟙 point := Subsingleton.elim _ _
  have state : selectedObject ⟶ (fixedRow.map (𝟙 (op point))).toFunctor.obj selectedObject := by
    simpa only [baseIdentity] using H.fiber
  exact state ≫ eqToHom (Functor.congr_obj rowIdentity selectedObject)

/-- The actual total positive edge reads as the same retained native H. -/
theorem total_positive_reads_native : readTotal totalPositive = selectedH := by
  change (selectedH ≫ eqToHom (Functor.congr_obj rowIdentity selectedObject).symm) ≫
    eqToHom (Functor.congr_obj rowIdentity selectedObject) = selectedH
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The original noninjective state survives in the actual whole fixed total. -/
theorem total_positive_noninjective :
    ¬ Function.Injective ((readTotal totalPositive).val.hom.onSort true) := by
  rw [total_positive_reads_native]
  exact selected_H_noninjective

/-- No actual whole fixed total edge reads as the same original wrong H. -/
theorem total_wrong_rejected :
    ¬ ∃ H : totalObject ⟶ totalObject, (readTotal H).val = selectedWrong := by
  rintro ⟨H, same⟩
  exact selected_wrong_has_no_fixed_H ⟨readTotal H, same⟩


end SHIGURE.SemanticChanges.TensorTheory.RetainedProperFixture

/- Same-leaf external addon after retained-proper-fixture-actual.lean.part.
Worker Lean/lake/Git/GH 0, production edits 0. The original K2 case is retained
as a generic-preimage auxiliary example. This K1 case is the shared-preserving
proper-context example required by Construction 7.5 (Chapter 7, lines 220–222).
It consumes the same raw model, raw nativeMap 1/0, wrongFixedMap, properContext,
chosen representatives, original proof trees and nonempty identification data.
-/

namespace SHIGURE.SemanticChanges.TensorTheory.RetainedProperFixture.SharedPreserving
open CategoryTheory Opposite TensorRealization

/-- The existing shared signature keeps only the fixed scalar and its zero primitive. -/
abbrev sharedNames := NativeGateExamples.fixedNames

/-- The existing internally lawless shared presentation imposes no new data Laws. -/
abbrev sharedTheory := sharedPrimitiveTheory (P := NativeGateExamples.theory)
  (K := NativeGateExamples.fixedSignature) sharedNames

/-- The actual preimage is taken inside the same original proper context. -/
abbrev retained := RetainedPointwise.rawSharedContext (K := sharedTheory) (P := NativeGateExamples.theory)
  (B := NativeGateExamples.theory) sharedNames sharedNames properContext

/-- Every original shared sort is retained; the removed sort is variable in this case. -/
theorem shared_sorts_kept (s : NativeGateExamples.fixedSignature.SortType) :
    Declaration.sort (sharedNames.val.onSort s) ∈ properContext.kept := by
  cases s
  exact keeps_fixed_none

/-- Every original shared primitive, including the nullary zero, is retained. -/
theorem shared_totals_kept (f : NativeGateExamples.fixedSignature.Total) :
    Declaration.total (sharedNames.val.onTotal f) ∈ properContext.kept := by
  cases f
  exact keeps_zero

/-- The dropped original carrier is outside the entire shared sort image. -/
theorem dropped_sort_variable :
    ∀ s : NativeGateExamples.fixedSignature.SortType,
      sharedNames.val.onSort s ≠ some false := by
  intro s
  cases s
  intro impossible
  cases impossible

/-- The original shared scalar appears in the actual preimage with its retention proof. -/
def keptSharedSort : retained.selected.signature.SortType := ⟨(), keeps_fixed_none⟩

/-- All original shared declarations survive in the actual preimage; no fixed condition is dropped. -/
theorem preimage_all_declarations (d : Declaration sharedTheory) : d ∈ retained.kept := by
  cases d with
  | sort s => cases s; exact ⟨keptSharedSort, rfl⟩
  | total f => cases f; exact ⟨⟨(), keeps_zero⟩, rfl⟩
  | quantity q => nomatch q
  | law l => nomatch l

/-- The original whole scalar-plus-zero data are read from the same original native model. -/
abbrev originalData : TensorStructure scalars NativeGateExamples.fixedSignature :=
  (fixedReduct (P := NativeGateExamples.theory) sharedNames scalars).obj (NativeGateExamples.model scalars)

/-- The same original native model belongs to the existing literal K1 fixed fiber. -/
abbrev originalObject : FixedModels (P := NativeGateExamples.theory) sharedNames scalars originalData :=
  NativeGateExamples.fixedObject scalars

/-- The same raw map 1/0 directly satisfies the original whole shared predicate. -/
theorem original_positive_fixes :
    NativeFixedReduct.Fixes (fixedReduct (P := NativeGateExamples.theory) sharedNames scalars)
      originalObject originalObject (NativeGateExamples.nativeMap scalars 1 0) :=
  NativeGateExamples.nativeMap_fixes scalars 1 0

/-- The same original wrong map fails the original whole shared predicate. -/
theorem original_negative_fixes :
    ¬ NativeFixedReduct.Fixes (fixedReduct (P := NativeGateExamples.theory) sharedNames scalars)
      originalObject originalObject NativeGateExamples.wrongFixedMap :=
  NativeGateExamples.wrongFixedMap_rejected

/-- The same independently chosen raw map enters the original existing fixed fiber. -/
abbrev originalH : originalObject ⟶ originalObject := NativeGateExamples.fixedMap scalars 1 0

/-- The actual selected shared inclusion targets the same proper endpoint signature. -/
abbrev selectedNames := RetainedPointwise.retainedNames (K := sharedTheory) (P := NativeGateExamples.theory) sharedNames properContext

/-- The actual full target fixed fiber receives the same original restricted model. -/
def selectedObject : RetainedPointwise.TargetFixedModels (K := sharedTheory) (P := NativeGateExamples.theory)
    sharedNames properContext scalars originalData :=
  (RetainedPointwise.retainedFixedModels (K := sharedTheory) (P := NativeGateExamples.theory) sharedNames properContext scalars originalData).obj originalObject

/-- The accepted pointwise consumer carries the same original raw H into that entire fixed fiber. -/
def selectedH : selectedObject ⟶ selectedObject :=
  (RetainedPointwise.retainedFixedModels (K := sharedTheory) (P := NativeGateExamples.theory) sharedNames properContext scalars originalData).map originalH

/-- The original whole model is unchanged before the same native context restriction. -/
theorem selected_object_native : selectedObject.val =
    (modelPullback properContext.inclusion scalars).obj (NativeGateExamples.model scalars) := rfl

/-- The same actual native raw map 1/0 is retained, rather than a newly specified H. -/
theorem selected_H_native : selectedH.val =
    (modelPullback properContext.inclusion scalars).map (NativeGateExamples.nativeMap scalars 1 0) := rfl

/-- Every actual shared fixed condition holds for that same whole retained H. -/
theorem selected_positive_fixes :
    NativeFixedReduct.Fixes (fixedReduct (P := properContext.selected) selectedNames scalars)
      selectedObject selectedObject selectedH.val :=
  (NativeFixedReduct.fixes_iff _ selectedObject selectedObject selectedH.val).2 selectedH.property

/-- The complete shared scalar carrier is fixed pointwise inside the proper context. -/
theorem selected_H_fixed_scalar (x : ℤ) : selectedH.val.hom.onSort false x = x := rfl

/-- The retained variable carrier still collapses under the same original H. -/
theorem selected_H_zero (x : ℤ) : selectedH.val.hom.onSort true x = 0 := by
  change (0 : ℤ) • x = 0
  exact zero_smul _ _

/-- Retaining every shared fixed condition does not force the original variable H to be injective. -/
theorem selected_H_noninjective : ¬ Function.Injective (selectedH.val.hom.onSort true) := by
  intro h
  exact Int.zero_ne_one (h ((selected_H_zero 0).trans (selected_H_zero 1).symm))

/-- The original wrong H is restricted to the same actual proper native endpoints. -/
def selectedWrong : selectedObject.val ⟶ selectedObject.val :=
  (modelPullback properContext.inclusion scalars).map NativeGateExamples.wrongFixedMap

/-- The original wrong H is rejected by the retained whole scalar-plus-zero fixed predicate. -/
theorem selected_wrong_rejected :
    ¬ NativeFixedReduct.Fixes (fixedReduct (P := properContext.selected) selectedNames scalars)
      selectedObject selectedObject selectedWrong := by
  intro fixed
  have maps : (fixedReduct (P := properContext.selected) selectedNames scalars).map selectedWrong =
      𝟙 ((fixedReduct (P := properContext.selected) selectedNames scalars).obj selectedObject.val) := by
    apply (cancel_mono (eqToHom selectedObject.property)).1
    simpa only [NativeFixedReduct.Fixes, Category.id_comp] using fixed
  have value := congrArg (fun H => H.onSort keptSharedSort (1 : ℤ)) maps
  change (2 : ℤ) * 1 = 1 at value
  norm_num at value

/-- No actual retained fixed H can read as the same original wrong native map. -/
theorem selected_wrong_has_no_fixed_H :
    ¬ ∃ H : selectedObject ⟶ selectedObject, H.val = selectedWrong := by
  rintro ⟨H, same⟩
  apply selected_wrong_rejected
  rw [← same]
  exact (NativeFixedReduct.fixes_iff _ selectedObject selectedObject H.val).2 H.property

/-- The original raw shared comparison uses the already specified nullary reflexive derivation. -/
def sharedWitness : ComparisonWitness
    (identityNameRepresentative.comp (sharedNameInterpretation (P := NativeGateExamples.theory) (Q := NativeGateExamples.theory) sharedNames sharedNames))
    (sharedNameInterpretation (P := NativeGateExamples.theory) (Q := NativeGateExamples.theory) sharedNames sharedNames) where
  sorts := rfl
  total f := by cases f; exact constantRefl
  quantity q := nomatch q

/-- The same raw shared derivation is supported from the fully retained K1 preimage. -/
private theorem shared_supported : ComparisonSupported sharedWitness retained properContext where
  total f := by rcases f with ⟨f, hf⟩; cases f; exact constant_support
  quantity q := by
    rcases q with ⟨q, _⟩
    change Empty at q
    exact Empty.elim q

/-- Every original index uses the same whole scalar-plus-zero shared vocabulary. -/
def names (i : Index) :
    Subsignature NativeGateExamples.fixedSignature (choices.presentation i).signature := sharedNames

/-- Every original theory arrow carries the original raw K1 shared comparison. -/
def kept {i l : Index} (f : i ⟶ l) : ComparisonWitness
    ((choices.rep f).comp (sharedNameInterpretation (P := choices.presentation i) (Q := choices.presentation i) (names i) (names i)))
    (sharedNameInterpretation (P := choices.presentation i) (Q := choices.presentation l) (names i) (names l)) := sharedWitness

/-- Every original theory arrow retains the same actual raw shared support. -/
def trees {i l : Index} (f : i ⟶ l) : ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (P := choices.presentation i) (names i))
      (B := choices.presentation i) (P := choices.presentation i) (names i) (names i) (contexts.val i))
    (contexts.val l) := shared_supported

/-- The accepted row factory retains all independent target fixed models and all native H. -/
abbrev fixedRow := FixedRetained.rows identifications contexts names kept trees scalars originalData

/-- The accepted total factory is reused on that entire shared-preserving proper row. -/
abbrev fixedTotal := FixedRetained.Total identifications contexts names kept trees scalars originalData

/-- The same original model restricted to the same proper context enters the actual full total. -/
def totalObject : fixedTotal := ⟨point, selectedObject⟩

/-- The original actual row unit identifies its identity theory pullback. -/
private theorem rowIdentity : (fixedRow.map (𝟙 (op point))).toFunctor = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (fixedRow.map_id (op point))

/-- The same noninjective native H is an actual edge of the full retained fixed total. -/
def totalPositive : totalObject ⟶ totalObject :=
  ⟨𝟙 point, selectedH ≫ eqToHom (Functor.congr_obj rowIdentity selectedObject).symm⟩

/-- Read every actual total edge at the same endpoints through the existing row unit. -/
def readTotal (H : totalObject ⟶ totalObject) : selectedObject ⟶ selectedObject := by
  have baseIdentity : H.base = 𝟙 point := Subsingleton.elim _ _
  have state : selectedObject ⟶ (fixedRow.map (𝟙 (op point))).toFunctor.obj selectedObject := by
    simpa only [baseIdentity] using H.fiber
  exact state ≫ eqToHom (Functor.congr_obj rowIdentity selectedObject)

/-- The actual total positive edge reads as exactly the original retained native H. -/
theorem total_positive_reads_native : readTotal totalPositive = selectedH := by
  change (selectedH ≫ eqToHom (Functor.congr_obj rowIdentity selectedObject).symm) ≫
    eqToHom (Functor.congr_obj rowIdentity selectedObject) = selectedH
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The actual full total still permits the same noninjective variable H while fixing all shared data. -/
theorem total_positive_noninjective :
    ¬ Function.Injective ((readTotal totalPositive).val.hom.onSort true) := by
  rw [total_positive_reads_native]
  exact selected_H_noninjective

/-- No actual shared-preserving fixed total edge can read as the original wrong H. -/
theorem total_wrong_rejected :
    ¬ ∃ H : totalObject ⟶ totalObject, (readTotal H).val = selectedWrong := by
  rintro ⟨H, same⟩
  exact selected_wrong_has_no_fixed_H ⟨readTotal H, same⟩

end SHIGURE.SemanticChanges.TensorTheory.RetainedProperFixture.SharedPreserving
