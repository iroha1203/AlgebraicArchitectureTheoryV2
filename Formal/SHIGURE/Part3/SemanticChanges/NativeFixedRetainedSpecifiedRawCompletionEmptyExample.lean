import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletion
import Formal.SHIGURE.Part2.Tensor.DomainExamples

/-! # Completion may introduce a new object over an originally empty datum -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory

/-- The strict original fiber of models on every raw primitive name. -/
private abbrev fullPrimitiveFiber {k : Type u} [CommRing k] {K : Signature.{u}}
    (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K) :=
  (modelProperty (RawShared.presentation (k := k) K) R).ι.Fiber raw

/-- An inadmissible primitive datum has an empty strict fiber, while its completion gives a specified model. -/
private theorem completion_inhabits {k : Type u} [CommRing k] {K : Signature.{u}}
    (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)
    (inadmissible : ¬ raw.AdmitsBaseChange) :
    IsEmpty (fullPrimitiveFiber R raw) ∧ Nonempty (fullPrimitiveFiber R (complete R raw).obj) := by
  constructor
  · refine ⟨fun X => inadmissible ?_⟩
    have fixed : X.val.obj = raw := X.property
    exact fixed ▸ X.val.property.1
  · let d := complete R raw
    exact ⟨⟨⟨d.obj, ⟨d.property, fun l => nomatch l⟩⟩, rfl⟩⟩

/-- The non-flat even-domain example gives an empty strict original fiber
whose completed strict fiber has an actual specified model. -/
theorem even_domain_completion_can_inhabit :
    let R := CommAlgCat.of ℤ ℤ
    ∃ (K : Signature.{0}) (raw : TensorDomainStructure.Diagrams R K),
      IsEmpty (fullPrimitiveFiber R raw) ∧ Nonempty (fullPrimitiveFiber R (complete R raw).obj) := by
  exact ⟨_, _, completion_inhabits (CommAlgCat.of ℤ ℤ) _
    TensorDomainStructure.evenUnaryModel_not_admitsBaseChange⟩

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
