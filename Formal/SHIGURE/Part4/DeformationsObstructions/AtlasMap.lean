import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasCuts
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalMap

/-! # The comparison from the internal complex to its Čech totalization -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Totalization
universe v w t z
variable {I : Type} [LinearOrder I] {X : Type v} {U : I → Set X}
  {K : CochainComplex Ab.{w} ℕ}

namespace Atlas
variable (A : Atlas U K)

/-- The internal complex augments the ordered Čech grid. -/
def augmentation : Augmentation A.grid K where
  restrict q := augment (A.cuts q)
  closed := A.closed
  natural := A.commute

/-- The comparison has the original internal complex as its source. -/
abbrev compare : K ⟶ A.grid.total := A.augmentation.comparison

/-- The comparison in degree one inserts the list of local corrections,
with no reidentifications along overlaps. -/
theorem compare_one (x : K.X 1) :
    A.compare.f 1 x = ((0 : Cochains (A.row 0) 1), augment (A.cuts 1) x) := rfl

/-- A degree zero cochain restricts without further components. -/
theorem compare_zero (x : K.X 0) : A.compare.f 0 x = augment (A.cuts 0) x := rfl

end Atlas

end SHIGURE.Cech
