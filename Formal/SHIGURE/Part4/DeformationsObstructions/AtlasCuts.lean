import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasData
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowAugment
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffLow

/-! # Compatibility of the internal restriction with the two differentials -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Totalization
universe v w t z
variable {I : Type} [LinearOrder I] {X : Type v} {U : I → Set X}
  {K : CochainComplex Ab.{w} ℕ}

namespace Atlas
variable (A : Atlas U K)

/-- Cut to an intersection in a specified internal degree. -/
def cuts (q : ℕ) (B : Region U) : K.X q →+ sections (A.row q) B :=
  ((A.cut B).f q).hom

omit [LinearOrder I] in
/-- Composing with a face restriction projects directly to the overlap. -/
theorem cuts_res (q : ℕ) {B C : Region U} (h : B ≤ C) (x : K.X q) :
    res (A.row q) h (A.cuts q C x) = A.cuts q B x :=
  ConcreteCategory.congr_hom (congrArg (fun f => f.f q) (A.natural h)) x

/-- Both ways of reaching the double overlap give the same section. -/
theorem closed (q : ℕ) (x : K.X q) :
    delta (A.row q) 0 (augment (A.cuts q) x) = 0 := by
  funext s
  rw [delta_zero]
  exact sub_eq_zero.mpr
    ((A.cuts_res q (face_le U s 0) x).trans (A.cuts_res q (face_le U s 1) x).symm)

/-- Restricting and taking the internal differential commute. -/
theorem commute (q : ℕ) (x : K.X q) :
    act (A.vertical q) 0 (augment (A.cuts q) x) =
      augment (A.cuts (q+1)) (K.d q (q+1) x) := by
  funext s
  exact ConcreteCategory.congr_hom ((A.cut (overlap U s)).comm q (q+1)) x

end Atlas

end SHIGURE.Cech
