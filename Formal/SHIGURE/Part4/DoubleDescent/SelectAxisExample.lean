import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisData
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesUnitExample

/-! # Choosing either unit direction on the two labels of Example 10.5 -/

noncomputable section
namespace SHIGURE.Transition.Grid.UnitExample
open CategoryTheory AlgebraicGeometry Copying MixedSquare.Example
variable (S : Scheme.{0})

/-- The two diagonal directions use the same category of sheaves. -/
abbrev axes (_ : Bool) := 𝟭 (ZariskiSheaf S)

/-- The actual unit tests and both ordered mixed faces. -/
abbrev tests :=
  Residual.valid (r := axes S) (s := axes S) (J := fun _ _ _ => ZariskiSheaf S)
    (fun _ => unit S) (fun _ _ _ => unitFace S)

/-- Either direction can be selected on the same two labels. -/
def chooseAxis (i : Bool) :=
  Residual.select (r := axes S) (s := axes S) (J := fun _ _ _ => ZariskiSheaf S)
    (fun _ => unit S) (fun _ _ _ => unitFace S) i

/-- Selection keeps the label object. Switching just one diagonal
cannot supply data for the same functor. -/
theorem selection_contrast (x : S) (i : Bool) :
    let X : (tests S).FullSubcategory :=
      ⟨residual S (Iso.refl _), (residual_unit_contrast S x).1⟩
    ((chooseAxis S i).obj X).obj.obj = two S ∧
    ¬ tests S (residual S (MixedSquare.Example.swap S)) :=
  ⟨rfl, (residual_unit_contrast S x).2⟩

end SHIGURE.Transition.Grid.UnitExample
