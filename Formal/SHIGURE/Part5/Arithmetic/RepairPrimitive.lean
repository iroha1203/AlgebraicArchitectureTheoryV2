import Formal.SHIGURE.Part5.Arithmetic.PrimitiveNative
import Formal.SHIGURE.Part5.Arithmetic.ReflectionProjection
import Formal.SHIGURE.Part5.Arithmetic.RepairAll

/-!
# 第16章 §16.7・定理16.29　原始比較での全修復と指定修復

## Implementation notes

全欠陥での比較と一つの目標修復への比較には、ともに構成11.20 で生成した射を使う。
全修復については低次数の二条件を残し、単一の欠陥の消滅から復元を主張しない。
指定修復の検査では像の類だけを使うと目標の選択が消えるので、実際の補正を
整数核の第二成分に残す。
-/

open CategoryTheory Quiver
universe u v w t i j m n s r w' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {T : TowerMap.Triple p q p' q' X Y}
open TowerMap
variable (L : Layout K) (S : Set L.Candidate) (u : Preserves T H H')

open SHIGURE.Exhaustion SHIGURE.Diagnostic
open SHIGURE.IntegerRegulator.Reflection HomologicalComplex
attribute [local instance high] Prod.instModule

/-- 定理11.22 と定理16.29。構成11.20 の指定データを保つ塔の比較で、全ての閉欠陥に
対する圏同値の条件を、低次数の二同型と生成した整数比較の錐の射影像で判定する。 -/
theorem native_all_iff_projection :
    (∀ δ : (L.scopedComplex H S).X 2, (L.scopedComplex H S).d 2 3 δ = 0 →
      (Recovery.compare (u.native L S) δ).IsEquivalence) ↔
      IsIso (homologyMap (u.native L S) 0) ∧ IsIso (homologyMap (u.native L S) 1) ∧
        LinearMap.range (SHIGURE.IntegerRegulator.Reflection.projection
          (inducedMap (phi T R R') (base_edge u.base) L S H H') 2 (2-1) (sub_add_cancel 2 1)) = ⊥ := by
  rw [inducedMap_eq L S u, compare_all_iff, reflects_iff_projection]

variable (e : L.P.Fixed H) (a : H.Coherent) (e' : L.P.Fixed H') (a' : H'.Coherent)
    (A : Repair H' L S)

/-- 定理11.21 で指定する目標修復から定理16.29 の核の対を作る。
第11章の両側の固定条件と整合性により、元の右辺が比較先の補正の微分に写る。 -/
def nativeBlock (e : L.P.Fixed H) (a : H.Coherent) (e' : L.P.Fixed H') (a' : H'.Coherent) (A : Repair H' L S) :
    (block (regrade.map (u.native L S)) 2).ker := by
  refine ⟨⟨(target L H S e a).val, (edges L H' S).symm A.solve.h⟩,
    (mem_ker_block _ _ _).mpr ⟨(target L H S e a).property, ?_⟩⟩
  have he : ((complex L H' S).d 1 2).hom ((edges L H' S).symm A.solve.h) =
      (target L H' S e' a').val :=
    (equation_iff L H' S e' a' _).mpr (by rw [AddEquiv.apply_symm_apply]; exact A.solve.equation)
  have hm := congrArg Subtype.val (native_target L S u e a e' a')
  rw [mapCocycle_val] at hm
  exact hm.trans he.symm

/-- 構成16.28 と定理11.21。核の対を元のセルで読むと、符号付き欠陥と
指定した修復の許可補正をともに回収する。 -/
theorem nativeBlock_coordinates :
    faces L H S (nativeBlock L S u e a e' a' A).val.1 = -L.P.defect H e ∧
    edges L H' S (nativeBlock L S u e a e' a' A).val.2 = A.solve.h :=
  ⟨faces_target L H S e a, (edges L H' S).apply_symm_apply _⟩

end SHIGURE.Ariadne.Integral
