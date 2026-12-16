import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisMaps
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisCover
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeCollapse

/-! # The polynomial declaration tests on every fppf cover in Theorem 10.6 -/

noncomputable section
namespace SHIGURE.PolySupport.AxisExample
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolyDecl.Example
  SheafPolynomialBasicExamples PolyBridge.Example SchemeDescent
universe v

/-- For any two covers of the three-sort example, every coefficient chart
passes the declaration tests. At least one chart distinguishes the collapse
from the identity, even when a given member of the cover may be empty. -/
theorem family_contrast (K : DeclarationCover (DeclarationContext.full presentation))
    (C : FppfCover.{0,v} base) :
    let D := wholeContext (P := presentation) (fun _ => 1) zeroBounds base
    let E := D.compare K ⋙ (D.valid K).ι
    let L := fun a => baseChange (fun _ => 1) zeroBounds K (C.f a)
    (∀ a, (wholeContext (fun _ => 1) zeroBounds (C.X a)).valid K
      ((L a).move (E.obj model))) ∧
    ∃ a, (L a).apply.map (E.map lifted) ≠ (L a).apply.map (E.map (𝟙 model)) := by
  intro D E L
  refine ⟨(valid_iff_fppf _ _ K C _).mp ((D.compare K).obj model).property, ?_⟩
  by_contra! h
  letI := compare_equiv (fun _ => 1) zeroBounds base K
  have e : E.map lifted = E.map (𝟙 model) :=
    fppf_hom_ext (fun _ => 1) zeroBounds K C h
  apply recovered_collapse.2
  rw [E.map_injective e]
  infer_instance

end SHIGURE.PolySupport.AxisExample
