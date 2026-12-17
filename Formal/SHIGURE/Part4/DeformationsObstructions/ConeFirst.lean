import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSum

/-! # Contraction when the chosen vertex is already present -/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}
variable {S : Set I} {G : Type w} [AddCommGroup G]

/-- Every face except the first still starts at the chosen vertex and
hence contributes zero to the contracted cochain. -/
theorem first (hi : i ∈ S) (x : Row S G (n+1)) (s : Simplex I (n+1))
    (hs : Supported S s) (e : i = s 0) : d (lower hi x) s hs = x s hs := by
  subst i
  rw [split,lower_of_lt _ _ _ _ (room s)]
  have z (k : Fin (n+1)) : lower hi x (face s k.succ) (hs.face k.succ) = 0 :=
    lower_of_eq _ _ _ _ (retained s k).symm
  simp only [z,zsmul_zero,Finset.sum_const_zero,sub_zero]
  exact row_eq x _ _ (restore s)

end SHIGURE.Cech.Cone
