import Mathlib.Algebra.Module.Submodule.Ker
import Formal.SHIGURE.Part5.Arithmetic.ScopedDifferential
import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference

/-!
# 構成16.28　修復の差と整数再同定

## Implementation notes

第11章の許可範囲での修復 A から B への射に合わせ、補正の差を B から A を引く向きに取る。
定理 C.5 は整数コサイクルを入力に取るため、商での類を取る前に差を一次の座標に戻す。
有限性と基底は算術判定に移る段階で使う。
-/

open CategoryTheory
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (L : Layout K) (H : Frame K R) (S : Set L.Candidate)
  (A B : Repair H L S)

/-- 構成16.28 の同じ許可範囲 S の二修復から作る一次整数コサイクル。
閉性は定理11.5 の補正の差から従う。 -/
def difference : LinearMap.ker ((complex L H S).d 1 2).hom :=
  ⟨(edges L H S).symm (B.difference A).val, by
    apply LinearMap.mem_ker.mpr
    apply (faces L H S).injective
    rw [d1_apply, AddEquiv.apply_symm_apply, map_zero]
    exact (B.difference A).property⟩

/-- 構成16.28 の差を第11章の二修復の補正座標で読むための補題。 -/
theorem edges_difference :
    edges L H S (difference L H S A B).val = (B.difference A).val :=
  (edges L H S).apply_symm_apply _

/-- 構成16.28 の整数再同定条件。同じ許可範囲 S の二修復に定理11.5 を適用し、
禁止辺を保つ零次の元を未知数として再同定の存在を判定する。 -/
theorem reident_iff :
    Nonempty (A ⟶ B) ↔
    ∃ x, ((complex L H S).d 0 1).hom x = (difference L H S A B).val := by
  rw [← B.gap_zero_iff A, Repair.gap, L.class1_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(vertices L H S).symm b, (edges L H S).injective ?_⟩
    rw [d0_apply, AddEquiv.apply_symm_apply, edges_difference, hb]
  · rintro ⟨x, hx⟩
    refine ⟨vertices L H S x, ?_⟩
    rw [← d0_apply, hx, edges_difference]

end SHIGURE.Ariadne.Integral
