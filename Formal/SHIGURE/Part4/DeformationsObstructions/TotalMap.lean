import Formal.SHIGURE.Part4.DeformationsObstructions.TotalAugment

/-! # The comparison from the internal complex to the total complex -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Augmentation
variable {B : Grid.{w}} {K : CochainComplex Ab.{w} ℕ} (E : Augmentation B K)

/-- Restricting global cochains introduces no horizontal discrepancy.
The last summand has cover degree zero and hence positive vertical sign. -/
theorem commute (n q j : ℕ) (e : q+n = j) (x : K.X j) :
    B.diff n q (E.insert n q j e x) =
      E.insert (n+1) q (j+1) (by omega) (K.d j (j+1) x) := by
  induction n generalizing q with
  | zero =>
    change q = j at e
    subst j
    change B.diff 0 q (E.restrict q x) =
      (0,E.restrict (q+1) (K.d q (q+1) x))
    rw [B.diff_zero,E.closed,E.natural]
  | succ n ih =>
    rw [E.insert_succ,B.diff_rest,E.insert_succ (n+1),ih]

/-- The actual map into the native total cochain complex. -/
def comparison : K ⟶ B.total where
  f n := AddCommGrpCat.ofHom (E.insert n 0 n (Nat.zero_add n))
  comm' i j h := by
    have e : i + 1 = j := h
    subst j
    rw [B.total_d]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      E.commute i 0 i (Nat.zero_add i) x)

/-- Read the comparison without unfolding the total complex. -/
theorem comparison_apply (n : ℕ) (x : K.X n) :
    E.comparison.f n x = E.insert n 0 n (Nat.zero_add n) x := rfl

end Augmentation

end SHIGURE.Totalization
