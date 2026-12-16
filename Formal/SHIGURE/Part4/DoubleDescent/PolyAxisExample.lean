import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisIdentity
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeCollapse

/-! # Testing the polynomial declaration axis of Definition 10.4 -/

noncomputable section
namespace SHIGURE.PolySupport.AxisExample
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolyDecl.Example
  SheafPolynomialBasicExamples PolyBridge.Example
universe u v w t a b' c d

/-- For any declaration cover of the Chapter 7 three-sort model, the identity
and collapse remain distinct after restricting both declarations and coefficients. -/
theorem contrast (K : DeclarationCover (DeclarationContext.full presentation)) :
    let D := wholeContext (P := presentation) (fun _ => 1) zeroBounds base
    let E := D.compare K ⋙ (D.valid K).ι ⋙
      (baseChange (fun _ => 1) zeroBounds K (𝟙 base)).apply
    IsIso (E.map (𝟙 model)) ∧ E.map lifted ≠ E.map (𝟙 model) := by
  intro D E
  letI := compare_equiv (fun _ => 1) zeroBounds base K
  letI := id_faithful (fun _ => 1) zeroBounds K base
  refine ⟨inferInstance, fun h => recovered_collapse.2 ?_⟩
  rw [E.map_injective h]
  infer_instance

end SHIGURE.PolySupport.AxisExample
