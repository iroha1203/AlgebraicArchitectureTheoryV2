import Formal.SHIGURE.Part4.DeformationsObstructions.TotalRemove

/-! # Descending a total cochain whose differential is global -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Augmentation
variable {B : Grid.{w}} {K : CochainComplex Ab.{w} ℕ} (E : Augmentation B K)

/-- In positive degree a global right hand side descends along with the
cochain. All changes made in the process are total coboundaries. -/
theorem reduce (H : E.Exact) (n q j : ℕ) (e : q+(n+1) = j)
    (z : B.diag (n+1) q) (y : K.X (j+1))
    (h : B.diff (n+1) q z = E.insert (n+2) q (j+1) (by omega) y) :
    ∃ (x : K.X j) (b : B.diag n q),
      K.d j (j+1) x = y ∧ z = E.insert (n+1) q j e x + B.diff n q b := by
  induction n generalizing q with
  | zero =>
    subst j
    obtain ⟨t,b,hb,ht⟩ := E.remove H 0 q _ rfl z y h
    obtain ⟨x,hx,he⟩ := E.last H (q+1) t y ht
    exact ⟨x,b,hx,by rw [hb,he]; rfl⟩
  | succ n ih =>
    obtain ⟨t,b,hb,ht⟩ := E.remove H (n+1) q j e z y h
    obtain ⟨x,a,hx,ha⟩ := ih (q+1) (by omega) t ht
    refine ⟨x,B.rest n q a + b,hx,?_⟩
    rw [hb,ha,map_add,map_add,B.diff_rest,E.insert_succ (n+1)]
    exact add_assoc _ _ _

end Augmentation

end SHIGURE.Totalization
