import Formal.SHIGURE.Part4.Ariadne.ReferenceFaces

/-! # Extracting the actual face defect in Construction 11.2

## Implementation notes

Use the right path as the fixed strong lift. Its comparison with
the adjusted left path determines the sign of the defect. No
vanishing or cochain equation is imposed on the face data.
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

/-- The comparison of the actual paths has a unique kernel coordinate. -/
theorem exists_defect (f : K.F) :
    ∃! a : R.A (K.tgt f),
      R.path (K.left f) ≫ arrow (H.compare f) = R.path (K.right f) ≫ R.act a := by
  obtain ⟨b, hb, _⟩ := Strong.kernel_difference (R.strong_path (K.right f))
    (Strong.comp (R.strong_path (K.left f)) (Strong.iso _ (H.compare f).val))
    (R.projected_path _) (H.aligns f).symm
  let a := (R.coordinates (K.tgt f)).symm (Additive.ofMul b)
  refine ⟨a, hb.symm, fun c hc => ?_⟩
  exact R.cancel_act (R.first (K.right f)) (hc.symm.trans hb.symm)

/-- The actual defect with values in the additive projection kernel. -/
def delta (f : K.F) : R.A (K.tgt f) := (H.exists_defect f).choose

/-- Equation (11.2) in categorical composition order. -/
theorem delta_spec (f : K.F) :
    R.path (K.left f) ≫ arrow (H.compare f) = R.path (K.right f) ≫ R.act (H.delta f) :=
  (H.exists_defect f).choose_spec.left

/-- Every coordinate producing the observed comparison is the defect. -/
theorem delta_unique (f : K.F) (a : R.A (K.tgt f))
    (ha : R.path (K.left f) ≫ arrow (H.compare f) = R.path (K.right f) ≫ R.act a) :
    a = H.delta f := (H.exists_defect f).choose_spec.right a ha

/-- The zero test is exactly the face law imposed on actual operations. -/
theorem delta_zero_iff (f : K.F) :
    H.delta f = 0 ↔ R.path (K.left f) ≫ arrow (H.compare f) = R.path (K.right f) := by
  constructor
  · intro h
    rw [H.delta_spec, h, R.act_zero, Category.comp_id]
  · intro h
    symm
    apply H.delta_unique
    rw [R.act_zero, Category.comp_id, h]

end Frame
end SHIGURE.Ariadne
