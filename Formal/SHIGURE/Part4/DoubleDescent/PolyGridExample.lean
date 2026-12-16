import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCoeffChart
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeCollapse

/-! # The three-sort example on a polynomial grid in Definition 10.4 -/

noncomputable section
namespace SHIGURE.PolyGrid.Example
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolyDecl.Example PolySupport
  SheafPolynomialBasicExamples PolyBridge.Example SchemeDescent
universe u v w t a b' c d

/-- At the end of the first coefficient comparison of Theorem 10.6,
the collapse and identity are distinguishable for any two covers. -/
theorem grid_contrast (C : FppfCover.{0,v} base)
    (K : DeclarationCover (DeclarationContext.full presentation)) :
    let D := wholeContext (P := presentation) (fun _ => 1) zeroBounds base
    let E := D.compare K ⋙ (D.valid K).ι ⋙ Transition.forget _ _ ⋙
      coeffChart C (fun _ => 1) zeroBounds K
    IsIso (E.map (𝟙 model)) ∧ E.map lifted ≠ E.map (𝟙 model) := by
  intro D E
  letI := compare_equiv (fun _ => 1) zeroBounds base K
  letI := coeffChart_equiv C (fun _ => 1) zeroBounds K
  refine ⟨inferInstance, fun h => recovered_collapse.2 ?_⟩
  rw [E.map_injective h]
  infer_instance

end SHIGURE.PolyGrid.Example
