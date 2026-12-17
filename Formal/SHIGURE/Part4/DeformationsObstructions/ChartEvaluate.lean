import Formal.SHIGURE.Part4.DeformationsObstructions.ChartIdealClosed

/-! # Evaluating the universal relations on the relative cell complex -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K)
namespace Constants
variable {P K L} {S : Type u} [CommRing S] [Algebra k S]
  (c : P.Constants K L S)
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
variable [Finite (Edge V)]
variable (v : c.Valid)
universe z
variable {N : Type z} [AddCommGroup N] [Module k N] (f : c.relations →ₗ[k] N)

/-- Apply the functional on the ideal, keeping the original target of each face. -/
def evaluate : (P.tensor N).C2 K :=
  (Change.onModule P f).faces K (c.idealFaces v)

/-- Every functional on the relation ideal preserves the fixed zeros. -/
theorem evaluate_fixed (i : K.F) (hi : i ∈ L.P.faces) :
    c.evaluate v f i = 0 := by
  rw [evaluate,Change.faces,ideal_relative _ v i hi,map_zero]

/-- This is a cocycle for the original three-cell differential. -/
theorem evaluate_closed : (P.tensor N).d2 K (c.evaluate v f) = 0 := by
  funext i
  rw [evaluate,← Change.d2,ideal_closed,Pi.zero_apply,map_zero,Pi.zero_apply]

/-- The coordinates are the values of the functional on the generators. -/
theorem evaluate_entry (i : K.F) (j : Fin (Module.finrank k (P.A (K.tgt i)))) :
    Chart.read k (P.A (K.tgt i)) N (TensorProduct.comm k _ _ (c.evaluate v f i)) j =
      f (c.entry v i j) := by
  have e (A : Type v) [AddCommGroup A] [Module k A] (x : A ⊗[k] c.relations) :
      TensorProduct.comm k A N (f.lTensor A x) =
        f.rTensor A (TensorProduct.comm k A c.relations x) := by
    induction x with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul => rfl
  change Chart.read k _ _ (TensorProduct.comm k _ N
    (f.lTensor (P.A (K.tgt i)) (c.idealFaces v i))) j = _
  rw [e,Chart.read_map,idealFaces,← TensorProduct.comm_symm k c.relations (P.A (K.tgt i)),
    LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]

end Constants
end Core

end SHIGURE.AffineReduction
