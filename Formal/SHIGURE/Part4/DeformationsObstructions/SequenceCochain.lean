import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceDiagram
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceInvert
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverFinite
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffLow

/-! # One-cochains for (13.5) in coordinates -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- There is exactly one increasing pair on this cover. -/
theorem unique_edge (s : Simplex (Fin 2) 1) : s = edge := by
  have h : s 0 < s 1 := s.strictMono (by decide)
  have a : s 0 = 0 := by apply Fin.ext; change (s 0).val = 0; omega
  have b : s 1 = 1 := by apply Fin.ext; change (s 1).val = 1; omega
  ext i
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl|rfl
  · exact congrArg Fin.val a
  · exact congrArg Fin.val b

/-- Every one-cochain is a cocycle since there is no increasing triple. -/
theorem closed (x : Cochains coeff 1) : delta coeff 1 x = 0 := by
  funext s
  have e : IsEmpty (Simplex (Fin 2) 2) :=
    isEmpty_simplex_of_card_le (by rw [Nat.card_fin])
  exact (e.false s).elim

/-- Convert the ordered pair entry to the homogeneous group on D(6). -/
def onEdge : Cochains coeff 1 ≃+ Group (away 6) where
  toFun x := linear (cut code_edge.dvd) (x edge)
  invFun g s := linear (cut (show (6 : ℤ) ∣ code (overlap U s) by
    rw [unique_edge s,code_edge])) g
  left_inv x := by
    funext s
    obtain rfl := unique_edge s
    rfl
  right_inv _ := rfl
  map_add' x y := map_add (linear (cut code_edge.dvd)) (x edge) (y edge)

/-- Reading the initial coordinate identifies the entire group of one-cochains. -/
def readEdge : Cochains coeff 1 ≃+ away 6 := onEdge.trans six

/-- Coordinate formula for the differential computation. -/
theorem read_apply (x : Cochains coeff 1) :
    readEdge x = cut code_edge.dvd ((x edge).val 0) := rfl

end SHIGURE.Alternating
