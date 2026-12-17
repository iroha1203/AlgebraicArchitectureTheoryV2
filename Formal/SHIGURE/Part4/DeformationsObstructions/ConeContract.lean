import Formal.SHIGURE.Part4.DeformationsObstructions.ConeBefore
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeFirst

/-! # Contraction and exactness in all positive cover degrees -/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}
variable {S : Set I} {G : Type w} [AddCommGroup G]

/-- On every simplex the two cases give the same contraction identity. -/
theorem contract (hi : IsLeast S i) (x : Row S G (n+1)) :
    ∀ s hs, d (lower hi.1 x) s hs + lower hi.1 (d x) s hs = x s hs := by
  intro s hs
  rcases cases_first hi hs with e | e
  · rw [before _ _ _ _ e,add_comm,sub_add_cancel]
  · rw [first _ _ _ _ e,lower_of_eq _ _ _ _ e,add_zero]

/-- Contraction kills a zero cochain. -/
theorem lower_zero (hi : i ∈ S) :
    ∀ s hs, lower hi (fun (_ : Simplex I (n+1)) _ => (0 : G)) s hs = 0 := by
  intro s hs
  by_cases e : i < s 0
  · exact lower_of_lt _ _ _ _ e
  · exact dif_neg e

/-- The same formula provides a primitive, without choosing one by exactness. -/
theorem primitive (hi : IsLeast S i) (x : Row S G (n+1)) (h : d x = fun _ _ => 0) :
    d (lower hi.1 x) = x := by
  funext s hs
  have e := contract hi x s hs
  rw [h,lower_zero,add_zero] at e
  exact e

end SHIGURE.Cech.Cone
