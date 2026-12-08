import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedLocalAdmission
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextExamples

/-! # Local scalar extension with a proper selection of specified partial operations -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained.RawLocal.UnaryExample

open CategoryTheory TensorRealization UnaryContextExample

private abbrev choices := ChosenContextExamples.choices false
private abbrev contexts := ChosenContextExamples.retainedContext
private abbrev context := keep .p
private def index : Discrete Unit := ⟨()⟩

private def wholeNames : Subsignature theory.signature theory.signature :=
  ⟨SignatureNames.identity _, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩

private abbrev shared := RawShared.presentation (k := ℚ) theory.signature
private abbrev sharedPreimage := RetainedPointwise.Specified.retainedContext (K := shared) wholeNames context
private abbrev sharedInclusion := RetainedPointwise.Specified.sharedNames (K := shared) wholeNames context

/-- The actual preimage contains the unary (p), while the same-typed (q) is outside its image. -/
theorem retained_partial_names :
    (∃ p : sharedPreimage.selected.signature.Partial, sharedInclusion.val.onPartial p = .p) ∧
      ¬ ∃ q : sharedPreimage.selected.signature.Partial, sharedInclusion.val.onPartial q = .q := by
  refine ⟨⟨⟨.p, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨q, hq⟩
  have present : q.val ∈ context.partials := q.property
  change q.val = .q at hq
  rw [hq] at present
  exact same_total_context_distinct_partial_values.2.1 present

private def raw : TensorDomainStructure.Diagrams scalars theory.signature :=
  (fixedReduct (P := theory) wholeNames scalars).obj model

private def source : FixedRetained.Models choices contexts (fun _ => wholeNames) scalars raw index :=
  (RetainedPointwise.Specified.retainedFixedModels (K := shared) wholeNames context scalars raw).obj
    ⟨model, rfl⟩

private abbrev image :=
  ((localCoefficientChange choices contexts (fun _ => wholeNames) (𝟙 scalars) raw index source).obj source).val

private def p : context.partials := ⟨.p, rfl⟩

private def markedOriginal : source.val.obj.dom p :=
  ⟨PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ)), trivial⟩

private def markedImage : image.obj.dom p :=
  (TensorDomainStructure.unitSubmodule (source.val.obj.dom p)).symm markedOriginal

/-- In the actual coefficient image, the transported marked input is nonzero
and its partial value reads as (1) under the native scalar unit. -/
theorem retained_scalar_partial_at_one :
    markedImage ≠ 0 ∧ TensorRealization.scalarUnit (image.obj.partialValue p markedImage) = (1 : ℚ) := by
  have value : TensorRealization.scalarUnit (image.obj.partialValue p markedImage) = (1 : ℚ) := by
    letI := (𝟙 scalars : scalars ⟶ scalars).hom.toRingHom.toAlgebra
    change TensorRealization.scalarUnit (extendTypedPartial scalars (source.val.obj.dom p).subtype
      (source.val.obj.partialValue p) (source.val.property.1 p) markedImage) = _
    rw [TensorDomainStructure.unitSubmodule_partial, markedImage, LinearEquiv.apply_symm_apply]
    exact same_total_context_distinct_partial_values.2.2.2.1
  refine ⟨?_, value⟩
  intro zero
  rw [zero, map_zero, map_zero] at value
  exact (by decide : (1 : ℚ) ≠ 0) value.symm

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained.RawLocal.UnaryExample
