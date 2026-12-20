import Formal.SHIGURE.Part5.Arithmetic.RepairPrimitive
import Formal.SHIGURE.Part5.Arithmetic.RepairFiber
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-!
# 第16章 §16.7　構成11.20 の指定修復上での存在判定

## Implementation notes

元と先の辺座標の間に立つ実際の修復関手を使い、整数核の第二成分を指定修復に固定する。
辺補正の像だけを比較すると頂点での再同定が失われるため、錐の次数 0 の両成分を
それぞれ許可された頂点再同定と元の修復に変換する。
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
variable (e : L.P.Fixed H) (a : H.Coherent) (e' : L.P.Fixed H') (a' : H'.Coherent)
    (A : Repair H' L S)

/-- 定理11.21 と定理16.29。両側で固定条件と整合性を満たす構成11.20 の比較では、
指定修復から得た整数核の対の錐類が零であることと、その修復を元の修復と
比較先の許可された頂点再同定から得られることが同値である。 -/
theorem native_block_class_zero_iff :
    Recovery.project (Recovery.Cone.complex (u.native L S)) 1
      (blockCocycle (u.native L S) (nativeBlock L S u e a e' a' A)) = 0 ↔
      ∃ (B : Repair H L S) (b : L.C0 R' S),
        A.solve.h = ((u.repairs L S).obj B).solve.h + L.d0 R' S b := by
  rw [block_class_zero_iff]
  constructor
  · rintro ⟨x,y,hx,hy⟩
    let sol : Solution H L S :=
      ⟨edges L H S x, (equation_iff L H S e a x).mp hx⟩
    refine ⟨sol.realize, vertices L H' S y, ?_⟩
    rw [← native_repair, Solution.solve_realize]
    change A.solve.h = edges L H' S ((regrade.map (u.native L S)).f 1
      ((edges L H S).symm (edges L H S x))) + _
    rw [AddEquiv.symm_apply_apply, ← d0_apply, ← map_add, ← hy]
    exact (nativeBlock_coordinates L S u e a e' a' A).2.symm
  · rintro ⟨B,b,hb⟩
    refine ⟨(edges L H S).symm B.solve.h, (vertices L H' S).symm b,
      (equation_iff L H S e a _).mpr ?_, ?_⟩
    · rw [AddEquiv.apply_symm_apply]
      exact B.solve.equation
    · apply (edges L H' S).injective
      rw [(nativeBlock_coordinates L S u e a e' a' A).2, map_add, native_repair,
        d0_apply, AddEquiv.apply_symm_apply]
      exact hb

end SHIGURE.Ariadne.Integral
