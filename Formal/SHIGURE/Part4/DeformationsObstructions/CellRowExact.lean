import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowAugment
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowDelta
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeLinear

/-! # Exactness of the augmented row by contracting every cell -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Cone
universe u v w t z r
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {M : Coeff.{u,v,w} U} {Y : Ab.{r}} {cut : ∀ A, Y →+ sections M A} {n : ℕ}

namespace Coordinates
variable (P : Coordinates.{u,v,w,t,z,r} M Y cut)

variable [Finite I]
include P

omit [Finite I] in
/-- Global values agree on all overlaps, giving the other inclusion
in exactness at cover degree zero. -/
theorem delta_augment (y : Y) : delta M 0 (augment cut y) = 0 := by
  apply P.determine
  intro j
  rw [P.read_delta,P.read_augment,P.read_zero]
  funext s hs
  rw [d_zero]
  exact sub_self _

omit [Finite I] in
/-- A closed cochain restricts to a closed row for each cell. -/
theorem closed (x : Cochains M n) (h : delta M n x = 0) (j : P.J) :
    d (P.read x j) = fun _ _ => 0 := by
  rw [← P.read_delta,h,P.read_zero]

/-- Read the common value from the least available member for each cell. -/
theorem glue (x : Cochains M 0) (h : delta M 0 x = 0) :
    ∃ y, augment cut y = x := by
  choose i hi using fun j => least (P.covered j)
  refine ⟨P.ambient.symm (fun j => base (hi j).1 (P.read x j)),P.determine ?_⟩
  intro j
  rw [P.read_augment,AddEquiv.apply_symm_apply]
  exact constant_of_closed (hi j) _ (P.closed x h j)

/-- Assemble the primitives of the cell rows into a Čech primitive. -/
theorem positive (x : Cochains M (n+1)) (h : delta M (n+1) x = 0) :
    ∃ y, delta M n y = x := by
  choose i hi using fun j => least (P.covered j)
  refine ⟨P.assemble (fun j => lower (hi j).1 (P.read x j)),P.determine ?_⟩
  intro j
  rw [P.read_delta,P.read_assemble]
  exact primitive (hi j) _ (P.closed x h j)

end Coordinates

end SHIGURE.Cech
