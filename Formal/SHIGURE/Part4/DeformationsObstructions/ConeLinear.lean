import Formal.SHIGURE.Part4.DeformationsObstructions.ConeContract
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeZero

/-! # Additivity of the augmented Čech contraction and exactness in degree zero

For the cellwise contraction following (12.3), each cover index in `S`
contains the given cell. Its coefficient group is fixed throughout the row.
-/

noncomputable section
namespace SHIGURE.Cech.Cone
universe u w
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}
variable {S : Set I} {G : Type w} [AddCommGroup G]

/-- In the contraction after (12.3), `lower` reads both summands on the
same extended simplex, or vanishes on both if insertion is impossible. -/
theorem lower_add (hi : i ∈ S) (x y : Row S G (n+1)) (s : Simplex I n)
    (hs : Supported S s) :
    lower hi (fun t ht => x t ht + y t ht) s hs = lower hi x s hs + lower hi y s hs := by
  by_cases e : i < s 0
  · rw [lower_of_lt hi _ s hs e, lower_of_lt hi x s hs e, lower_of_lt hi y s hs e]
  · have z (a : Row S G (n+1)) : lower hi a s hs = 0 := dif_neg e
    rw [z, z, z, add_zero]

/-- In degree zero of the same contraction, `base` evaluates both summands
at a single supporting vertex. -/
theorem base_add (hi : i ∈ S) (x y : Row S G 0) :
    base hi (fun s hs => x s hs + y s hs) = base hi x + base hi y := rfl

/-- Exactness at cover degree zero after (12.3). The least supporting
vertex supplies a cell value whose augmentation recovers the cocycle. -/
theorem constant_of_closed (hi : IsLeast S i) (x : Row S G 0) (h : d x = fun _ _ => 0) :
    constant S (base hi.1 x) = x := by
  funext s hs
  have e := contract_zero hi x s hs
  rw [h, lower_zero, add_zero] at e
  exact e

end SHIGURE.Cech.Cone
