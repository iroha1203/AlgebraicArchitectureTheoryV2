import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasMap
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowExact
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalQuasi

/-! # Comparison with the Čech totalization of product rows -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Totalization
universe v w t z
variable {I : Type} [LinearOrder I] {X : Type v} {U : I → Set X}
  {K : CochainComplex Ab.{w} ℕ}

namespace Atlas
variable (A : Atlas U K)

variable [Finite I]

/-- Row exactness is a consequence of the cell presentations, which can
have different index types and coefficient groups in different degrees. -/
theorem exact_rows (P : ∀ q, Coordinates.{0,v,w,t,z,w} (A.row q) (K.X q) (A.cuts q)) :
    A.augmentation.Exact where
  injective q := (P q).injective
  glue q := (P q).glue
  positive _ q := (P q).positive

/-- No contraction needs to commute with the internal differential. -/
theorem quasi (P : ∀ q, Coordinates.{0,v,w,t,z,w} (A.row q) (K.X q) (A.cuts q)) :
    QuasiIso A.compare :=
  A.augmentation.quasi (A.exact_rows P)

end Atlas

end SHIGURE.Cech
