import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesResidual
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeUnitExample

/-! # Two residual directions on the shared sort of Example 10.5 -/

noncomputable section
namespace SHIGURE.Transition.Grid.UnitExample
open CategoryTheory AlgebraicGeometry Copying MixedSquare.Example
variable (S : Scheme.{0})

/-- All pair comparisons on the two diagonal tests. -/
def unitFace : Face (𝟭 (ZariskiSheaf S)) (𝟭 _) (𝟭 _) (𝟭 _) (ZariskiSheaf S) :=
  ⟨𝟭 _, 𝟭 _, 𝟭 _, 𝟭 _, (diagonal S).left, (diagonal S).right⟩

/-- Only one transition can differ from the identity. -/
def residual (e : two S ≅ two S) :
    Residual.Raw (fun _ : Bool => 𝟭 (ZariskiSheaf S)) (fun _ => 𝟭 _) :=
  ⟨two S, Pi.isoMk fun i => if i then e else Iso.refl _⟩

/-- A residual test cannot be dropped even when the other unit equation holds. -/
theorem residual_unit_contrast (x : S) :
    let V := Residual.valid (r := fun _ : Bool => 𝟭 (ZariskiSheaf S)) (s := fun _ => 𝟭 _)
      (J := fun _ _ _ => ZariskiSheaf S) (fun _ => unit S) (fun _ _ _ => unitFace S)
    V (residual S (Iso.refl _)) ∧ ¬ V (residual S (MixedSquare.Example.swap S)) := by
  intro V
  refine ⟨⟨fun i => ?_, fun i j _ => ?_⟩, fun h => swap_ne _ x (h.1 true)⟩
  · cases i <;> rfl
  · cases i <;> cases j <;> exact (pair S (Iso.refl _)).mixed

end SHIGURE.Transition.Grid.UnitExample
