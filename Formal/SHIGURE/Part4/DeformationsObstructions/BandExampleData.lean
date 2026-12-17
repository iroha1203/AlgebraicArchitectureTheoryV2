import Formal.SHIGURE.Part4.DeformationsObstructions.BandData

/-! # A one-object groupoid with integer automorphisms -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}

namespace Test

/-- Composition adds integer displacements. -/
def integers : Groupoid.{0} Unit where
  Hom _ _ := ℤ
  id _ := 0
  comp x y := x + y
  id_comp := zero_add
  comp_id := add_zero
  assoc := add_assoc
  inv := Neg.neg
  inv_comp := neg_add_cancel
  comp_inv := add_neg_cancel

/-- Four names for the same nonempty open. -/
def repeated (_ : Fin 4) : Set Unit := Set.univ

/-- The same object is available globally, with identity restriction on arrows. -/
def diagram : Diagram.{0,0,0,0,0} repeated where
  G := Unit
  Obj _ := Unit
  cat _ := integers
  obj _ := ()
  cut := fun {_ _} _ {_ _} f => f
  cut_id _ _ := rfl
  cut_comp := fun {_ _} _ {_ _ _} _ _ => rfl
  cut_self _ := rfl
  cut_cut := fun {_ _ _} _ _ {_ _} _ => rfl

/-- Constant integer coefficients. -/
def coeff : Coeff.{0,0,0} repeated := (Functor.const _).obj (AddCommGrpCat.of ℤ)

/-- An independent choice of sign for each identification. -/
def signed (e : Fin 4 → (ℤ ≃+ ℤ)) : Band diagram coeff where
  iota {_} {i} _ := (e i).toEquiv
  add {_} {i} _ a b := map_add (e i) a b
  natural := fun {_ _} _ {_} _ _ => rfl

/-- Every label is available on every intersection. -/
theorem inside (A : Region repeated) (i : Fin 4) : A ≤ piece repeated i :=
  Set.subset_univ _

end Test

end SHIGURE.Banded
