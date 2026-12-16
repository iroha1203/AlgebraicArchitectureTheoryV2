import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveData
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveExample

/-! # A defect at just one index of a family of sheaf transitions -/

noncomputable section
namespace SHIGURE.SheafCover.Example
open AlgebraicGeometry CategoryTheory Transition.Family
variable (S : Scheme.{0})

/-- Two rows of two open charts. Only the second row can be changed. -/
def rows (A : Nerve.Raw (cover S) names) :=
  (bundle (fun _ : Bool => Nerve.source (cover S) names)
    (fun _ => Nerve.target (cover S) names)).obj
      (fun i => if i then A else (Nerve.pack (datum S)).obj)

/-- Keeping the first row valid cannot mask the failure in the second. -/
theorem rows_contrast (x : S) :
    let test := valid (fun _ : Bool => Nerve.source (cover S) names)
      (fun _ => Nerve.target (cover S) names) (fun _ => Nerve.valid (cover S) names)
    test (rows S (Nerve.pack (datum S)).obj) ∧ ¬ test (rows S (flipped S)) := by
  refine ⟨fun i => ?_, fun h => (unit_contrast S x).2 (h true)⟩
  cases i <;> exact (unit_contrast S x).1

end SHIGURE.SheafCover.Example
