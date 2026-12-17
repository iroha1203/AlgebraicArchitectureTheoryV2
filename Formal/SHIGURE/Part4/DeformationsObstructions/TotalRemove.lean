import Formal.SHIGURE.Part4.DeformationsObstructions.TotalExact

/-! # Eliminating one positive cover component -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Grid

/-- A diagonal with zero first entry belongs to the remaining diagonal. -/
theorem remainder (B : Grid.{w}) (n q : ℕ)
    (z : B.diag (n+1) q) (hz : B.first (n+1) q z = 0) : ∃ t, z = B.rest n q t := by
  obtain ⟨a,t,rfl⟩ := B.decompose n q z
  rw [map_add,B.first_top,B.first_rest,add_zero] at hz
  exact ⟨t,by rw [hz,map_zero,zero_add]⟩

end Grid

namespace Augmentation
variable {B : Grid.{w}} {K : CochainComplex Ab.{w} ℕ} (E : Augmentation B K)

/-- A primitive of the leading component removes it, leaving the prescribed
differential on the remaining diagonal. -/
theorem remove (H : E.Exact) (n q j : ℕ) (e : q+(n+1) = j)
    (z : B.diag (n+1) q) (y : K.X (j+1))
    (h : B.diff (n+1) q z = E.insert (n+2) q (j+1) (by omega) y) :
    ∃ (t : B.diag n (q+1)) (b : B.diag n q),
      z = B.rest n q t + B.diff n q b ∧
      B.diff n (q+1) t = E.insert (n+1) (q+1) (j+1) (by omega) y := by
  obtain ⟨a,ha⟩ := H.positive n q _ (E.first_closed (n+1) q _ _ z y h)
  let b := B.top n q a
  have hz : B.first (n+1) q (z - B.diff n q b) = 0 := by
    rw [map_sub,B.first_diff,B.first_top,ha,sub_self]
  obtain ⟨t,ht⟩ := B.remainder n q _ hz
  refine ⟨t,b,sub_eq_iff_eq_add.mp ht,B.rest_injective (n+1) q ?_⟩
  rw [← B.diff_rest,← ht,map_sub,B.twice,sub_zero,h,E.insert_succ]

end Augmentation

end SHIGURE.Totalization
