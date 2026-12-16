import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeSquare
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclExample

/-! # Identification and separation after retyping a polynomial operation -/

noncomputable section
namespace SHIGURE.PolyBridge.Example
open AlgebraicGeometry CategoryTheory PolynomialRealizations
  SheafPolynomialQuadraticExamples PolyDecl PolyDecl.Example

/-- Use any identification of a new input with the integral line. -/
def read {I : base.Modules} (e : I ≅ line) (h : SchemeDescent.IsFiniteLocallyFreeModule I)
    (v : Bounded line line 2) : Bounded I line 2 :=
  readValue e h line_finiteLocallyFree line_finiteLocallyFree v

/-- After retyping, identities still distinguish the square from the zero operation. -/
theorem contrast {I : base.Modules} (e : I ≅ line)
    (h : SchemeDescent.IsFiniteLocallyFreeModule I) :
    Square (read e h quadratic) (read e h quadratic) (𝟙 I) (𝟙 line) ∧
    ¬ Square (read e h quadratic) (read e h vanish) (𝟙 I) (𝟙 line) := by
  refine ⟨Square.identity _, fun k => PolyDecl.Example.contrast.2 ?_⟩
  intro T p x
  have a := k T p (x ≫ (Scheme.Modules.pullback p).map e.inv)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at a ⊢
  simp only [read, readValue_app] at a
  rwa [Category.assoc, Iso.map_inv_hom_id, Category.comp_id] at a

/-- A sort with two occurrences keeps two distinct input positions. -/
theorem repeated :
    positions (fun _ : Unit => ()) [(), ()] ⟨(), .here⟩ ≠
      positions (fun _ : Unit => ()) [(), ()] ⟨(), .there .here⟩ := by
  intro h
  have := congrArg (fun v => v.2.position) ((positions _ _).injective h)
  exact Nat.zero_ne_one this

end SHIGURE.PolyBridge.Example
