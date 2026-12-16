import Formal.SHIGURE.Part4.Ariadne.ChangeFrame

/-! # Actual comparisons under the reference change in Theorem 11.5

## Implementation notes

The new suffix differs from the original path by a kernel action.
By Lemma 11.3 the old transported comparison commutes with this action,
so it satisfies the transport equation for the new path. This argument
applies before imposing the three-cell equalities of Setting 11.1.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R) (a : R.C1)

/-- Uniqueness in (11.1) identifies the transported face comparisons
over the composite projection for the two choices of reference lifts. -/
theorem rebase_suffix (f : K.F) (b : Path (K.tgt f) y) :
    (H.rebase a).suffix f b = H.suffix f b := by
  apply Strong.cancel_vertical ((R.rebase a).strong_path b)
  rw [(H.rebase a).suffix_spec, R.rebase_path, Category.assoc (R.path b),
    H.suffix_central, ← Category.assoc (R.path b), H.suffix_spec, Category.assoc]
  rfl

variable {b c : Path x y}

/-- The reference change in Theorem 11.5 preserves both orientations
of a face application, including the inverse comparison. -/
theorem rebase_move (e : Step K.toFaces b c) :
    (H.rebase a).move e = H.move e := by
  cases e with
  | positive f _ r => exact H.rebase_suffix a f r
  | negative f _ r => exact congrArg Inv.inv (H.rebase_suffix a f r)

/-- The product of comparisons in Setting 11.1 is unchanged in its
original order, even in a noncommutative vertical group. -/
theorem rebase_paste (d : Script K.toFaces b c) :
    (H.rebase a).paste d = H.paste d := by
  induction d with
  | nil => rfl
  | cons d e ih => exact congrArg₂ (· * ·) (H.rebase_move a e) ih

/-- Theorem 11.5 preserves and reflects the three-cell condition of
Setting 11.1 for an arbitrary change of reference lifts. -/
theorem rebase_coherent_iff : (H.rebase a).Coherent ↔ H.Coherent := by
  change (∀ g : K.G, (H.rebase a).paste (K.upper g) = (H.rebase a).paste (K.lower g)) ↔ _
  simp only [H.rebase_paste a]
  rfl

end Frame
end SHIGURE.Ariadne
