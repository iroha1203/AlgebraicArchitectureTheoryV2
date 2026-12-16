import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainComparison
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeExample

/-! # A retained partial constant on a declaration cover of Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorBridge.Example
open AlgebraicGeometry CategoryTheory TensorMono.Example
open TensorDecl.Example (presentation)
variable (K : DeclarationCover context)

/-- The actual value on the retained domain distinguishes the two
models on every piece containing the partial constant. -/
theorem value_contrast (i : K.Index)
    (h : Declaration.partialOp () ∈ (K.piece i).declarations) :
    let B := fun v => (keep (K.subset i) _).obj (model v)
    TensorDomains.value (B (𝟙 line)).obj ⟨(),h⟩ = 𝟙 line ∧
      TensorDomains.value (B 0).obj ⟨(),h⟩ ≠ 𝟙 line := by
  intro B
  have e (v : line ⟶ line) : TensorDomains.value (B v).obj ⟨(),h⟩ = v :=
    (keep_value (K.subset i) (model v) ⟨(),h⟩).trans (read_value v)
  exact ⟨e _, fun q => nonzero (q.symm.trans (e _))⟩

/-- The declaration comparison detects the original noninvertible collapse. -/
theorem retained_collapse :
    let F := (retainedContext (Spec (CommRingCat.of ℤ)) presentation).compare K
    IsIso (F.map (𝟙 (model 0))) ∧ ¬ IsIso (F.map collapse) := by
  intro F
  letI := retained_equiv (Spec (CommRingCat.of ℤ)) K
  exact ⟨inferInstance, fun _ => collapse_not_isIso (isIso_of_reflects_iso _ F)⟩

end SHIGURE.TensorBridge.Example
