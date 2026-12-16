import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeMaps
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeCollapse

/-! # A polynomial collapse on both paths of the mixed square of Definition 10.4 -/

noncomputable section
namespace SHIGURE.PolyBridge.Example
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolyDecl.Example
  SheafPolynomialBasicExamples

/-- Naturality in Theorem 10.6 for the total polynomial fragment of Setting 10.1.
The comparison along any scheme map to the given base is an isomorphism
while the original state map cannot be inverted. The model has the three original
sorts, a nullary parameter, a total operation and a quantity. -/
theorem exchange_collapse {T : Scheme.{0}} (f : T ⟶ base)
    {V : DeclarationContext presentation} (h : V ≤ DeclarationContext.full presentation) :
    let L := (PolySupport.restriction (P := presentation) (fun _ => 1) zeroBounds base h ⋙
      sheafPolynomialModelPullback f)
    let R := (sheafPolynomialModelPullback f ⋙
      PolySupport.restriction (P := presentation) (fun _ => 1) zeroBounds T h)
    let e : L ≅ R := exchange f (fun _ => 1) zeroBounds h
    L.map lifted ≫ e.hom.app model = e.hom.app model ≫ R.map lifted ∧
      IsIso (e.hom.app model) ∧ ¬ IsIso lifted := by
  intro L R e
  exact ⟨e.hom.naturality lifted, inferInstance, recovered_collapse.2⟩

end SHIGURE.PolyBridge.Example
