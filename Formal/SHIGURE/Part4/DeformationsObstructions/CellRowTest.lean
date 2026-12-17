import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowData
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffTest

/-! # One free integer cell on the two identical pieces -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Cone
universe u v w t z r
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {M : Coeff.{u,v,w} U} {Y : Ab.{r}} {cut : ∀ A, Y →+ sections M A} {n : ℕ}


namespace Test

/-- An integer is exactly a tuple with one entry. -/
def singleton (J : Type) [Subsingleton J] (j : J) : ℤ ≃+ (J → ℤ) where
  toFun a _ := a
  invFun f := f j
  left_inv _ := rfl
  right_inv f := funext fun k => congrArg f (Subsingleton.elim _ k)
  map_add' _ _ := rfl

/-- Restriction preserves the integer everywhere. -/
def cuts : ∀ A, ℤ →+ sections integers A := fun _ => AddMonoidHom.id ℤ

/-- Both indices see the sole cell, including at their intersection. -/
def model : Coordinates.{0,0,0,0,0,0} integers (AddCommGrpCat.of ℤ) cuts where
  J := Unit
  G _ := AddCommGrpCat.of ℤ
  support _ := Set.univ
  covered _ := ⟨0,trivial⟩
  ambient := singleton _ ()
  piece _ := singleton _ ⟨(), fun _ => trivial⟩
  project _ _ _ := rfl
  natural _ _ := rfl

/-- The two choices have distinct entries at the same cell. -/
theorem different :
    model.piece (point 0) (choices (point 0)) ⟨(),fun _ => trivial⟩ ≠
    model.piece (point 1) (choices (point 1)) ⟨(),fun _ => trivial⟩ :=
  (by decide : (0 : ℤ) ≠ 1)

end Test

end SHIGURE.Cech
