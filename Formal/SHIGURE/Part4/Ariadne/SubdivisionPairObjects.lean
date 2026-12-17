import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeVertex
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeDifferential
import Formal.SHIGURE.Part4.Ariadne.RepairInverse
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Products.Basic

/-! # The object coordinates of Theorem 11.12

## Implementation notes

Use mathlib's codiscrete category for the pair groupoid. Work with
the ambient equation so the construction also compares empty fibers
when the fixed faces do not obey their laws.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- The two ambient equations agree, with no permission or
fixed-face hypotheses. -/
theorem equation (a : F.selection.C1) :
    F.selection.d1 (shape e K) a = -(F.frame H).delta ↔
      R.d1 K (F.collapse a) = -H.delta := by
  rw [← (F.faceEquiv K).injective.eq_iff, map_neg, F.face_delta]
  rw [F.collapse_d1]
  rfl

/-- Contract a solution and retain the arbitrary first correction.
The inverse splits its old correction using the specified parameter. -/
def solutionPair :
    Solution (F.frame H) (layout e L) (scope e L h S) ≃ Solution H L S × Codiscrete F.Mid where
  toFun A := (⟨(F.edgeScope L h S A.h).1, (F.equation H A.h.val).mp A.equation⟩,
    ⟨(F.edgeScope L h S A.h).2⟩)
  invFun B := ⟨(F.edgeScope L h S).symm (B.1.h,B.2.as), by
    apply (F.equation H _).mpr
    change R.d1 K (F.collapse (F.expand B.1.h.val B.2.as)) = -H.delta
    rw [F.collapse_expand]
    exact B.1.equation⟩
  left_inv A := Solution.ext ((F.edgeScope L h S).symm_apply_apply A.h)
  right_inv B := Prod.ext
    (Solution.ext (congrArg Prod.fst ((F.edgeScope L h S).apply_symm_apply (B.1.h,B.2.as))))
    (congrArg Codiscrete.mk (congrArg Prod.snd
      ((F.edgeScope L h S).apply_symm_apply (B.1.h,B.2.as))))

/-- The corresponding bijection on the actual repairs and all lifts. -/
def repairPair :
    Repair (F.frame H) (layout e L) (scope e L h S) ≃
      Repair H L S × Codiscrete F.Mid :=
  (repairEquiv _ _ _).trans ((F.solutionPair L h S H).trans
    (Equiv.prodCongr (repairEquiv H L S).symm (Equiv.refl _)))

end Factor

end SHIGURE.Ariadne.Subdivision
