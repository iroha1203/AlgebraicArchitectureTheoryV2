import Formal.SHIGURE.Part4.Ariadne.ChangeOperations
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Exact inverse and scope naturality for the shifted equation of Theorem 11.5 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X}

variable (L : Layout K) (H : Frame K R) (a : R.C1) {S T : Set L.Candidate}

/-- Forget extra prohibitions and keep the entire shifted correction. -/
def anchoredInclusion (i : S ⊆ T) : Anchored H L S a ⥤ Anchored H L T a where
  obj A := {
    h := A.h
    equation := A.equation
    fixed := A.fixed
    forbidden := fun e he => A.forbidden e (fun f => he (i f))
  }
  map f := { b := L.inc0 R i f.b, target := f.target }
  map_id _ := AnchoredHom.ext rfl
  map_comp _ _ := AnchoredHom.ext rfl

/-- Shifting the coordinates commutes strictly with enlarging the scope. -/
theorem anchored_natural (i : S ⊆ T) :
    repairInclusion L H i ⋙ (anchoredEquivalence H L T a).functor =
      (anchoredEquivalence H L S a).functor ⋙ anchoredInclusion L H a i := rfl

/-- Going back to the actual operations commutes strictly with the same inclusion. -/
theorem anchored_inverse_natural (i : S ⊆ T) :
    anchoredInclusion L H a i ⋙ (anchoredEquivalence H L T a).inverse =
      (anchoredEquivalence H L S a).inverse ⋙ repairInclusion L H i := rfl

/-- The same vertex cochain acts before and after permission enlargement. -/
theorem anchored_translate_inclusion (i : S ⊆ T) (A : Anchored H L S a) (b : L.C0 R S) :
    (anchoredInclusion L H a i).obj (A.translate b) =
      ((anchoredInclusion L H a i).obj A).translate (L.inc0 R i b) := rfl

/-- The shift of origin intertwines the two vertex actions. -/
theorem anchored_translate (A : Solution H L S) (b : L.C0 R S) :
    (A.translate b).anchor a = (A.anchor a).translate b :=
  Anchored.ext (sub_add_eq_add_sub A.h.val a (R.d0 b.val)).symm

variable (S)

/-- Actual repairs and reidentifications are recovered strictly. -/
theorem anchored_forward_inverse :
    (anchoredEquivalence H L S a).functor ⋙ (anchoredEquivalence H L S a).inverse = 𝟭 _ := by
  change solveFunctor H L S ⋙ (anchorFunctor H L S a ⋙ restoreFunctor H L S a) ⋙
    realizeFunctor H L S = _
  rw [anchor_restore_id]
  exact solve_realize_id H L S

/-- Shifted corrections and vertex labels are recovered strictly. -/
theorem anchored_inverse_forward :
    (anchoredEquivalence H L S a).inverse ⋙ (anchoredEquivalence H L S a).functor = 𝟭 _ := by
  change restoreFunctor H L S a ⋙ (realizeFunctor H L S ⋙ solveFunctor H L S) ⋙
    anchorFunctor H L S a = _
  rw [realize_solve_id]
  exact restore_anchor_id H L S a

end SHIGURE.Ariadne
