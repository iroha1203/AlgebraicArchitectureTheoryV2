import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffLow

/-! # The sign of an actual difference on a repeated member in Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} (M : Coeff.{u,v,w} U) {n : ℕ}

namespace Test

/-- A two-member cover in which both indices see the same point. -/
def repeatedCover (_ : Fin 2) : Set Unit := Set.univ

/-- Constant integer coefficients on its nonempty intersection diagram. -/
def integers : Coeff.{0,0,0} repeatedCover :=
  (Functor.const _).obj (AddCommGrpCat.of ℤ)

/-- The two local choices have integer coordinates 0 and 1. -/
def choices : Cochains integers 0 := fun s => (show ℤ from (s 0).val)

/-- With indices in increasing order the difference reads one. -/
theorem difference :
    (show ℤ from delta integers 0 choices (OrderIso.refl (Fin 2)).toOrderEmbedding) = 1 := by
  rw [delta_zero]
  exact sub_zero (1 : ℤ)

/-- Reversing the sign changes this integer cochain. -/
theorem wrong_sign :
    (show ℤ from delta integers 0 choices (OrderIso.refl (Fin 2)).toOrderEmbedding) ≠ -1 :=
  difference.trans_ne (by decide)

end Test

end SHIGURE.Cech
