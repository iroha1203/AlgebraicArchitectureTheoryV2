import Formal.SHIGURE.Part4.Ariadne.ChangeReference

/-! # All reference lifts over a fixed core in Theorem 11.5

## Implementation notes

The ratio in the proof of Theorem 11.5 only uses the projection equation
of Setting 11.1. Taking a family of lifts directly allows changes of
reference even when the new reference operations violate a face Law.
Requiring a repair here would impose that Law and the scope restrictions.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}

namespace Selection
variable (R : Selection p q X)
  (c : ∀ e : Edge V, Vertical (p ⋙ q) (X e.2.1))
  (hc : ∀ e, projection p q _ (c e) = R.core e)

/-- Theorem 11.5 extracts the change of reference in the full edge group.
The common core places each ratio in the projection kernel of Setting 11.1. -/
def liftDifference : R.C1 := fun e =>
  let d : (projection p q (X e.2.1)).ker :=
    ⟨c e * (R.lift e)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hc, R.over, mul_inv_cancel]⟩
  (R.coordinates e.2.1).symm (Additive.ofMul ((verticalEquivKer p q _).symm d))

/-- The ratio formula for `liftDifference` in Theorem 11.5 fixes the order
of multiplication in the ambient vertical group. -/
theorem liftDifference_spec (e : Edge V) :
    R.iota (R.liftDifference c hc e) = c e * (R.lift e)⁻¹ := rfl

/-- Reconstruction in Theorem 11.5 recovers the given lifts over the core. -/
theorem newLift_liftDifference : R.newLift (R.liftDifference c hc) = c := by
  funext e
  change R.iota (R.liftDifference c hc e) * R.lift e = c e
  rw [R.liftDifference_spec, inv_mul_cancel_right]

/-- Uniqueness in Theorem 11.5 follows by cancelling the reference lifts
and using faithfulness of the kernel action in (11.1). -/
theorem newLift_injective : Function.Injective R.newLift := by
  intro a b hab
  funext e
  have he : R.iota (a e) * R.lift e = R.iota (b e) * R.lift e := congrFun hab e
  apply R.act_injective
  change arrow (R.iota (a e)) = arrow (R.iota (b e))
  rw [mul_right_cancel he]

/-- Every choice of reference lifts over the same core in Setting 11.1
determines a unique translation as in Theorem 11.5. -/
theorem existsUnique_newLift (hc : ∀ e, projection p q _ (c e) = R.core e) :
    ∃! a : R.C1, R.newLift a = c :=
  ⟨R.liftDifference c hc, R.newLift_liftDifference c hc, fun _ h =>
    R.newLift_injective (h.trans (R.newLift_liftDifference c hc).symm)⟩

/-- In Theorem 11.5 the translation back to the original coordinates
recovers the actual lifts, including those on physically fixed edges. -/
theorem rebase_newLift (a h : R.C1) :
    (R.rebase a).newLift h = R.newLift (h + a) := by
  funext e
  change R.iota (h e) * (R.iota (a e) * R.lift e) =
    (R.iota (h e) * R.iota (a e)) * R.lift e
  exact (mul_assoc _ _ _).symm

/-- The same lifts over the core have coordinates `h - a` after the
change of reference in Theorem 11.5. -/
theorem rebase_liftDifference (a : R.C1) :
    (R.rebase a).liftDifference c hc = R.liftDifference c hc - a := by
  apply (R.rebase a).newLift_injective
  rw [(R.rebase a).newLift_liftDifference, R.rebase_newLift, sub_add_cancel,
    R.newLift_liftDifference]

end Selection
end SHIGURE.Ariadne
