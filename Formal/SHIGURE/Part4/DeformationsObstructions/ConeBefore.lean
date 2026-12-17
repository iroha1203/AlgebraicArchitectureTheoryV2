import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSum

/-! # Contraction when the chosen vertex is strictly earlier -/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}
variable {S : Set I} {G : Type w} [AddCommGroup G]

/-- All noninitial faces of the cone give the corresponding terms of
the differential of the contraction. -/
theorem along_tail (hi : i ∈ S) (x : Row S G (n+1)) (s : Simplex I (n+1))
    (hs : Supported S s) (e : i < s 0) (k : Fin (n+2)) :
    x (face (prepend s e) k.succ) ((hs.extend hi e).face k.succ) =
      lower hi x (face s k) (hs.face k) := by
  rw [lower_of_lt hi x _ _ (before_face s e k)]
  exact row_eq x _ _ (exchange s e k)

/-- Inserting an earlier vertex and evaluating the differential there
isolates the original value minus the differential of the contraction. -/
theorem before (hi : i ∈ S) (x : Row S G (n+1)) (s : Simplex I (n+1))
    (hs : Supported S s) (e : i < s 0) :
    lower hi (d x) s hs = x s hs - d (lower hi x) s hs := by
  rw [lower_of_lt hi _ _ _ e,split,d_apply]
  apply congrArg₂ (· - ·)
  · exact row_eq x _ _ (drop s e)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [along_tail hi x s hs e k]

end SHIGURE.Cech.Cone
