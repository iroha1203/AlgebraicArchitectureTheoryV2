import Formal.SHIGURE.Part5.Arithmetic.PrimitiveBase
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveAction

/-!
# 定理16.29　修正された操作と全再同定の像

## Implementation notes

解の方程式と再同定を送る関手に基準操作と面比較の保存を適用する。補正成分だけを見ると再同定の矢の対応が残るため、塔の上段の関手で送った実際の射を照合する。
-/

open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {T : TowerMap.Triple p q p' q' X Y}
open TowerMap
variable (hb : ∀ e, send T (R.base e) = R'.base e)
  (hc : ∀ f, send T (arrow (H.compare f)) = arrow (H'.compare f))

variable (L : Layout K) (S : Set L.Candidate)

/-- 定理16.29 の実操作の比較。辺条件と欠陥の等式を式 (11.1) と (11.2) で解消する。 -/
def compareRepairs : Repair H L S ⥤ Repair H' L S :=
  sendRepairs (phi T R R') (base_edge hb) L S (base_defect hb hc)

/-- 定理16.29 の修復後の実操作は塔の上段の関手で送られる。 -/
theorem compareRepairs_op (a : Repair H L S) (e : Edge V) :
    send T (a.op e) = ((compareRepairs hb hc L S).obj a).op e :=
  (congrArg (send T) (congrFun a.adjusted_coord e)).symm.trans
    (base_adjusted hb a.coord e)

/-- 定理16.29 の再同定の各成分も塔の上段の関手で送られる。 -/
theorem compareRepairs_arrow {a b : Repair H L S} (g : a ⟶ b) (x : V) :
    arrow (((compareRepairs hb hc L S).map g).app x) = send T (arrow (g.app x)) := rfl

end SHIGURE.Ariadne.Integral
