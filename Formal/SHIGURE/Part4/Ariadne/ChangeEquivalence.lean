import Formal.SHIGURE.Part4.Ariadne.ChangeGroupoid

/-! # Restoring the original groupoid under a reference change in Theorem 11.5

## Implementation notes

All the labels of arrows are retained before and after subtracting
the reference shift. Use the two explicit inverse functors, so the
actual labels can be recovered at each vertex independently of any
choice of isomorphisms.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (a : R.C1)

/-- Shift every correction and retain every vertex label. -/
def anchorFunctor : Solution H L S ⥤ Anchored H L S a where
  obj := Solution.anchor a
  map {A B} f := {
    b := f.b
    target := by
      have e : B.h.val = A.h.val + R.d0 f.b.val := congrArg Subtype.val f.target
      change B.h.val - a = A.h.val - a + (show R.C1 from (R.rebase a).d0 f.b.val)
      rw [R.rebase_d0, e, sub_add_eq_add_sub]
  }
  map_id _ := AnchoredHom.ext rfl
  map_comp _ _ := AnchoredHom.ext rfl

/-- Return by adding the shift to the corrections. -/
def restoreFunctor : Anchored H L S a ⥤ Solution H L S where
  obj := Anchored.restore
  map {A B} f := {
    b := f.b
    target := by
      apply Subtype.ext
      change B.h + a = (A.h + a) + R.d0 f.b.val
      rw [AnchoredHom.target_d0 f, add_right_comm]
  }
  map_id _ := Translation.ext rfl
  map_comp _ _ := Translation.ext rfl

/-- The original equation and its arrows are recovered exactly. -/
theorem anchor_restore_id : anchorFunctor H L S a ⋙ restoreFunctor H L S a = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A => (anchorEquiv H L S a).left_inv A) ?_
  intro A B f
  apply Translation.ext
  rw [Translation.comp_b, Translation.comp_b, Translation.eqToHom_b, Translation.eqToHom_b,
    zero_add, add_zero]
  rfl

/-- The affine equation and its arrows are recovered exactly. -/
theorem restore_anchor_id : restoreFunctor H L S a ⋙ anchorFunctor H L S a = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A => (anchorEquiv H L S a).right_inv A) ?_
  intro A B f
  apply AnchoredHom.ext
  rw [AnchoredHom.comp_b, AnchoredHom.comp_b, AnchoredHom.eqToHom_b, AnchoredHom.eqToHom_b,
    zero_add, add_zero]
  rfl

/-- The reference shift as a change of coordinates on the solution groupoid. -/
def anchorEquivalence : Solution H L S ≌ Anchored H L S a :=
  CategoryTheory.Equivalence.mk (anchorFunctor H L S a) (restoreFunctor H L S a)
    (eqToIso (anchor_restore_id H L S a).symm) (eqToIso (restore_anchor_id H L S a))

/-- The same groupoid of actual repairs is recovered with the old physical constraints. -/
def anchoredEquivalence : Repair H L S ≌ Anchored H L S a :=
  (solutionEquivalence H L S).trans (anchorEquivalence H L S a)

end SHIGURE.Ariadne
