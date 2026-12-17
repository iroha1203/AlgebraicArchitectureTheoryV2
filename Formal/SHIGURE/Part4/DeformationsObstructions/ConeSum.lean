import Formal.SHIGURE.Part4.DeformationsObstructions.ConeData
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeFaces

/-! # The leading face and the negative tail in the alternating differential -/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}
variable {S : Set I} {G : Type w} [AddCommGroup G]

/-- Evaluate the differential on the simplex of this cell. -/
theorem d_apply (x : Row S G n) (s : Simplex I (n+1)) (h : Supported S s) :
    d x s h = ∑ k : Fin (n+2), (-1 : ℤ)^k.val • x (face s k) (h.face k) := rfl

/-- Deleting the zeroth index changes the parity of every remaining sign. -/
theorem split (x : Row S G n) (s : Simplex I (n+1)) (h : Supported S s) :
    d x s h = x (face s 0) (h.face 0) -
      ∑ k : Fin (n+1), (-1 : ℤ)^k.val • x (face s k.succ) (h.face k.succ) := by
  rw [d_apply,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_zsmul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_zsmul,Finset.sum_neg_distrib,sub_eq_add_neg]

/-- For zero-cochains only the two endpoints remain. -/
theorem d_zero (x : Row S G 0) (s : Simplex I 1) (h : Supported S s) :
    d x s h = x (face s 0) (h.face 0) - x (face s 1) (h.face 1) := by
  rw [split,Fin.sum_univ_one]
  simp

end SHIGURE.Cech.Cone
