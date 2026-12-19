import Mathlib.Algebra.Module.Submodule.Ker
import Formal.SHIGURE.Part5.Arithmetic.ScopedDifferential
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-!
# 構成16.28　面の不一致と実際の修復

## Implementation notes

整数算術で求める右辺を第11章の相対不一致の負として定める。許可補正の座標に戻してから同じ比較と持ち上げで実際の操作に戻すため、固定辺・禁止辺の条件は未知数の型に含める。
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

variable (e : L.P.Fixed H) (a : H.Coherent)

/-- 構成16.28 の右辺 z。固定面の整合 e と 3 セルでの整合 a は第11章の入力。 -/
def target : LinearMap.ker ((complex L H S).d 2 3).hom :=
  ⟨(faces L H S).symm (-L.P.defect H e), by
    apply LinearMap.mem_ker.mpr
    apply (triples L H S).injective
    rw [d2_apply, AddEquiv.apply_symm_apply, map_neg, map_zero]
    exact (congrArg Neg.neg (L.P.defect_closed H e a)).trans neg_zero⟩

/-- 構成16.28 の整数コサイクルを元の面の座標で読み戻す。 -/
theorem faces_target : faces L H S (target L H S e a).val = -L.P.defect H e :=
  (faces L H S).apply_symm_apply _

/-- 構成16.28 の整数方程式は、許可範囲で実際に面の不一致を打ち消す条件と同値。 -/
theorem equation_iff (x : (complex L H S).X 1) :
    ((complex L H S).d 1 2).hom x = (target L H S e a).val ↔
    R.d1 K (edges L H S x).val = -H.delta := by
  rw [← (faces L H S).injective.eq_iff, d1_apply, faces_target,
    L.equation_iff S H e]

/-- 構成16.28 で同じ整数方程式の解から第11章の許可された修復を復元する。 -/
def realize (x : (complex L H S).X 1)
    (hx : ((complex L H S).d 1 2).hom x = (target L H S e a).val) : Repair H L S :=
  (⟨edges L H S x, (equation_iff L H S e a x).mp hx⟩ : Solution H L S).realize

/-- 構成16.28 の復元した操作は基準操作の後に補正座標を作用させたもの。 -/
theorem realize_op (x : (complex L H S).X 1)
    (hx : ((complex L H S).d 1 2).hom x = (target L H S e a).val) (d : Edge V) :
    (realize L H S e a x hx).op d = R.base d ≫ R.act ((edges L H S x).val d) := rfl

/-- 構成16.28 の整数修復存在の同値。逆向きには元の操作から許可補正を読む。 -/
theorem repair_iff :
    Nonempty (Repair H L S) ↔
    ∃ x, ((complex L H S).d 1 2).hom x = (target L H S e a).val := by
  constructor
  · rintro ⟨A⟩
    refine ⟨(edges L H S).symm A.solve.h, (equation_iff L H S e a _).mpr ?_⟩
    rw [AddEquiv.apply_symm_apply]
    exact A.solve.equation
  · rintro ⟨x,hx⟩
    exact ⟨realize L H S e a x hx⟩

end SHIGURE.Ariadne.Integral
