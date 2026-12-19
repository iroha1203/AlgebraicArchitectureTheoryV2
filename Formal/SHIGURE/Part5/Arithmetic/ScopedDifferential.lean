import Formal.SHIGURE.Part5.Arithmetic.ScopedDegree

/-!
# 構成16.28　整数次数での三つの微分

## Implementation notes

第11章の各微分と負次数への零延長を同じ自然同型で比較する。零延長で自然数の添字が整数に変わるため、各次数の値を原始操作に対応する加法群で明示する。
-/

open CategoryTheory Module
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (L : Layout K) (H : Frame K R) (S : Set L.Candidate)

/-- 構成16.28 での次数の取り替え。非負次数の座標を指定すると微分は元の値を保つ。 -/
private theorem differential (C : CochainComplex Ab.{u} ℕ) (a : ℕ) (b c : ℤ)
    (hb : (ComplexShape.embeddingUpIntGE 0).f a = b)
    (hc : (ComplexShape.embeddingUpIntGE 0).f (a+1) = c) :
    (regrade.obj C).d b c ≫ (nonnegative C hc).hom =
      (nonnegative C hb).hom ≫ integers.map (C.d a (a+1)) := by
  let K' := (integers.mapHomologicalComplex _).obj C
  change (K'.extend (ComplexShape.embeddingUpIntGE 0)).d b c ≫ _ = _
  unfold nonnegative
  rw [K'.extend_d_eq (ComplexShape.embeddingUpIntGE 0) hb hc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

/-- 構成16.28 の次数 0 の微分を元の許可複体の座標に戻す。 -/
theorem d0_apply (x : (complex L H S).X 0) :
    edges L H S (((complex L H S).d 0 1).hom x) =
      L.d0 R S (vertices L H S x) := by
  have he := differential (L.scopedComplex H S) 0 0 1 rfl rfl
  rw [Layout.scoped_d] at he
  exact congrArg (fun v : ULift.{max u v s r t} (L.C1 R S) => v.down)
    (ConcreteCategory.congr_hom he x)

/-- 構成16.28 の次数 1 の微分を元の許可複体の座標に戻す。 -/
theorem d1_apply (x : (complex L H S).X 1) :
    faces L H S (((complex L H S).d 1 2).hom x) =
      L.d1 R S (edges L H S x) := by
  have he := differential (L.scopedComplex H S) 1 1 2 rfl rfl
  rw [Layout.scoped_d] at he
  exact congrArg (fun v : ULift.{max u v s r t} (L.C2 R) => v.down)
    (ConcreteCategory.congr_hom he x)

/-- 構成16.28 の次数 2 の微分を元の許可複体の座標に戻す。 -/
theorem d2_apply (x : (complex L H S).X 2) :
    triples L H S (((complex L H S).d 2 3).hom x) =
      L.d2 R (faces L H S x) := by
  have he := differential (L.scopedComplex H S) 2 2 3 rfl rfl
  rw [Layout.scoped_d] at he
  exact congrArg (fun v : ULift.{max u v s r t} (L.C3 R) => v.down)
    (ConcreteCategory.congr_hom he x)

end SHIGURE.Ariadne.Integral
