import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowRead
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeZero

/-! # The augmentation in product coordinates -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Cone
universe u v w t z r
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {M : Coeff.{u,v,w} U} {Y : Ab.{r}} {cut : ∀ A, Y →+ sections M A} {n : ℕ}


/-- Simultaneous restriction to the singleton intersections. -/
def augment (cut : ∀ A, Y →+ sections M A) : Y →+ Cochains M 0 where
  toFun x _ := cut _ x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

namespace Coordinates
variable (P : Coordinates.{u,v,w,t,z,r} M Y cut)

/-- Each global value gives a constant row on the support of the cell. -/
theorem read_augment (x : Y) (j : P.J) :
    P.read (augment cut x) j = constant (P.support j) (P.ambient x j) := by
  funext s hs
  exact P.project s x ⟨j,hs⟩

include P in
/-- The cover detects every coordinate, irrespective of the number of cells. -/
theorem injective : Function.Injective (augment cut) := by
  intro x y h
  apply P.ambient.injective
  funext j
  obtain ⟨i,hi⟩ := P.covered j
  have e := congrArg (fun a => P.read a j) h
  dsimp only at e
  rw [P.read_augment,P.read_augment] at e
  exact congrArg (base hi) e

end Coordinates

end SHIGURE.Cech
