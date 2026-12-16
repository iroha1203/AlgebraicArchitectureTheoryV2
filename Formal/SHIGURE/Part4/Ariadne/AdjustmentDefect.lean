import Formal.SHIGURE.Part4.Ariadne.AdjustmentEdge
import Formal.SHIGURE.Part4.Ariadne.AdjustmentFace

/-! # Recovering the adjusted defect from actual edges in Lemma 11.3

## Implementation notes

The defect of the new operations is characterized by the same
equation (11.2) as the initial one. Use uniqueness after cancellation
of the corrected right path, without assuming that the new operations
already satisfy the comparisons.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

open Operations
variable (h : R.C1)

/-- Equation (11.2) on the adjusted paths, with the positive sign in Lemma 11.3. -/
theorem adjusted_spec (f : K.F) :
    path (R.adjusted h) (K.left f) ≫ arrow (H.compare f) =
    path (R.adjusted h) (K.right f) ≫ R.act ((H.delta + R.d1 K h) f) := by
  rw [R.adjusted_path, R.adjusted_path, Category.assoc, H.central, ← Category.assoc,
    H.delta_spec, Category.assoc, Category.assoc, ← R.act_add, ← R.act_add,
    Pi.add_apply, R.d1_face, add_assoc, sub_add_cancel, add_comm]

/-- The comparison equation on actual adjusted paths determines exactly
the coordinate computed by the differential. -/
theorem adjusted_defect_iff (f : K.F) (c : R.A (K.tgt f)) :
    path (R.adjusted h) (K.left f) ≫ arrow (H.compare f) =
    path (R.adjusted h) (K.right f) ≫ R.act c ↔ c = (H.delta + R.d1 K h) f := by
  constructor
  · intro e
    apply R.cancel_act (l := path (R.adjusted h) (K.right f))
    · rw [R.adjusted_path]
      exact Strong.comp (R.first _) (Strong.iso _ (R.vertical _).val)
    · exact e.symm.trans (H.adjusted_spec h f)
  · rintro rfl
    exact H.adjusted_spec h f

/-- The adjusted operations satisfy every actual comparison exactly
when their cochain solves the signed equation of Theorem 11.5. -/
theorem adjusted_iff :
    (∀ f, path (R.adjusted h) (K.left f) ≫ arrow (H.compare f) =
      path (R.adjusted h) (K.right f)) ↔ R.d1 K h = -H.delta := by
  have e : (∀ f, path (R.adjusted h) (K.left f) ≫ arrow (H.compare f) =
      path (R.adjusted h) (K.right f)) ↔ (0 : R.C2 K) = H.delta + R.d1 K h := by
    rw [funext_iff]
    exact forall_congr' fun f => by
      simpa only [R.act_zero, Category.comp_id] using H.adjusted_defect_iff h f 0
  rw [e, eq_comm, add_eq_zero_iff_neg_eq, eq_comm]

end Frame
end SHIGURE.Ariadne
