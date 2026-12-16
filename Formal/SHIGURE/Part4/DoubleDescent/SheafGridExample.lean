import Formal.SHIGURE.Part4.DoubleDescent.SheafGridTests
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverExample

/-! # Declaration tests on a two by two grid in Definition 10.4 -/

noncomputable section
namespace SHIGURE.SheafGrid.Example
open AlgebraicGeometry CategoryTheory MixedSquare.Example SheafSupport.AxisExample
  SheafCover.Example
variable (S : Scheme.{0})

/-- Keep the shared two labels and the two different private sorts.
Even one bad open prevents the entire family from passing the test. -/
theorem contrast (x : S) :
    let G := groupDeclarations (cover S) declarationCover
    let Q := vertical (cover S) declarationCover
    Q (G.obj fun _ => sample S (Iso.refl _)) ∧
    ¬ Q (G.obj fun (a : Bool) => if a then sample S (swap S) else sample S (Iso.refl _)) := by
  refine ⟨fun _ => (SheafSupport.AxisExample.contrast S x).1, fun h => ?_⟩
  exact (SheafSupport.AxisExample.contrast S x).2 (h true)

end SHIGURE.SheafGrid.Example
