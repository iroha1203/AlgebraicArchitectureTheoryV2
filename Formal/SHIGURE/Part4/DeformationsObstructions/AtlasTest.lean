import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasMap
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalExactTest

/-! # An integer complex on the two copies of one member -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Totalization
universe v w t z
variable {I : Type} [LinearOrder I] {X : Type v} {U : I → Set X}
  {K : CochainComplex Ab.{w} ℕ}


namespace Test

/-- The same internal complex is used on both members and their intersection. -/
def duplicate : Atlas repeatedCover Totalization.Test.internal where
  pieces := (Functor.const _).obj _
  cut _ := 𝟙 _
  natural _ := Category.comp_id _

/-- Every degree has the same single cell. -/
def productRow (q : ℕ) :
    Coordinates.{0,0,0,0,0,0} (duplicate.row q) (Totalization.Test.internal.X q)
      (duplicate.cuts q) where
  J := Unit
  G _ := AddCommGrpCat.of ℤ
  support _ := Set.univ
  covered _ := ⟨0,trivial⟩
  ambient := singleton _ ()
  piece _ := singleton _ ⟨(),fun _ => trivial⟩
  project _ _ _ := rfl
  natural _ _ := rfl

/-- The restriction of a global integer satisfies the matching condition. -/
theorem repeated_closed :
    duplicate.grid.h 0 1 (duplicate.augmentation.restrict 1 (1 : ℤ)) = 0 :=
  duplicate.closed 1 (1 : ℤ)

/-- Two unequal components fail matching in this same grid. -/
theorem mismatch : duplicate.grid.h 0 1 choices ≠ 0 := by
  intro h
  have e := congrFun h (OrderIso.refl (Fin 2)).toOrderEmbedding
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (difference.symm.trans e)

end Test

end SHIGURE.Cech
