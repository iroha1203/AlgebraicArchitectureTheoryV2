import Formal.SHIGURE.Part5.Arithmetic.PrimitiveTarget
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveIdentity
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveActual
import Formal.SHIGURE.Part4.Ariadne.TowerNativeSame

/-!
# 定理16.29　指定された比較の整数次数での作用

## Implementation notes

構成11.20 の元の比較を整数次数に移した射と、辺条件から作った有限検査の射が等しいことを示す。これにより式 (11.2) の右辺も各再同定も同じ写像で読める。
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
  {X : V → E} {Y : V → E'} {x y : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {T : TowerMap.Triple p q p' q' X Y}
open TowerMap
variable (L : Layout K) (S : Set L.Candidate) (u : Preserves T H H')

open SHIGURE.Exhaustion SHIGURE.Diagnostic

/-- 定理16.29 に渡した比較は構成11.20 の比較の整数次数への零延長に等しい。 -/
theorem inducedMap_eq :
    inducedMap (phi T R R') (base_edge u.base) L S H H' = regrade.map (u.native L S) := by
  rw [inducedMap, induced_eq]
  rfl

/-- 定理16.29 の二次で構成11.20 の比較は構成16.28 の閉元を保つ。
固定条件と整合性は二つの塔の指定欠陥を定める。 -/
theorem native_target (e : L.P.Fixed H) (a : H.Coherent) (e' : L.P.Fixed H') (a' : H'.Coherent) :
    mapCocycle (regrade.map (u.native L S)) 2 (target L H S e a) = target L H' S e' a' := by
  rw [← inducedMap_eq]
  exact induced_target _ _ _ _ _ _ (base_defect u.base u.compare) _ _ _ _

/-- 定理16.29 の一次で構成11.20 の比較は実修復の補正を運ぶ。 -/
theorem native_repair (A : Repair H L S) :
    edges L H' S (((regrade.map (u.native L S)).f 1).hom
      ((edges L H S).symm A.solve.h)) = ((u.repairs L S).obj A).solve.h := by
  rw [← inducedMap_eq, induced_edges, AddEquiv.apply_symm_apply, u.solve_edge]
  rfl

/-- 定理16.29 の零次で構成11.20 の比較はすべての再同定を運ぶ。 -/
theorem native_translation {A B : Repair H L S} (g : A ⟶ B) :
    vertices L H' S (((regrade.map (u.native L S)).f 0).hom
      ((vertices L H S).symm g.translate.b)) = ((u.repairs L S).map g).translate.b := by
  rw [← inducedMap_eq, induced_vertices, AddEquiv.apply_symm_apply]
  exact (u.solve_vertex L S g).symm

end SHIGURE.Ariadne.Integral
