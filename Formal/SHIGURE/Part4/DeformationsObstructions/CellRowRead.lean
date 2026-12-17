import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowData
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeData

/-! # Separating a row into the simplices of individual cells -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Cone
universe u v w t z r
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {M : Coeff.{u,v,w} U} {Y : Ab.{r}} {cut : ∀ A, Y →+ sections M A} {n : ℕ}

namespace Coordinates
variable (P : Coordinates.{u,v,w,t,z,r} M Y cut)

/-- Record the value at each supporting simplex of one cell. -/
def read (x : Cochains M n) (j : P.J) : Row (P.support j) (P.G j) n :=
  fun s hs => P.piece s (x s) ⟨j,hs⟩

/-- Put each supported entry back into the local product. -/
def assemble (x : ∀ j, Row (P.support j) (P.G j) n) : Cochains M n :=
  fun s => (P.piece s).symm (fun j => x j.val s j.property)

/-- Assembly retains each prescribed entry. -/
theorem read_assemble (x : ∀ j, Row (P.support j) (P.G j) n) (j : P.J) :
    P.read (P.assemble x) j = x j := by
  funext s hs
  rw [read,assemble,AddEquiv.apply_symm_apply]

/-- Reading all the cells distinguishes cochains even on empty overlaps. -/
theorem determine {x y : Cochains M n} (h : ∀ j, P.read x j = P.read y j) : x = y := by
  funext s
  apply (P.piece s).injective
  funext j
  exact congrFun (congrFun (h j.val) s) j.property

/-- Each cell of the zero cochain vanishes. -/
theorem read_zero (j : P.J) :
    P.read (0 : Cochains M n) j = fun _ _ => 0 := by
  funext s hs
  change P.piece s 0 ⟨j,hs⟩ = 0
  rw [map_zero]
  rfl

end Coordinates

end SHIGURE.Cech
