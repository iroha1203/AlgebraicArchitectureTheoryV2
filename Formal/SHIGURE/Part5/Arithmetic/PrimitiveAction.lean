import Formal.SHIGURE.Part5.Arithmetic.PrimitiveComparison
import Formal.SHIGURE.Part4.Ariadne.TowerRepairRead

/-!
# 定理16.29　指定欠陥を保つ比較による修復と再同定の移送

## Implementation notes

構成11.20 と同様に、定理11.5 の解と実修復の間の関手を使って修正作用を移す。
解の同型類に移ると微分が零の再同定が読めなくなるため、各射の頂点成分を保つ。
定理16.29 の辺輸送との可換性を `h`、基準操作と指定面比較の保存から式 (11.2) で
得る欠陥の等式を `hd` として、ここではこの二つから関手を構成する。
-/

open CategoryTheory
universe u v w t i j m n s r w' t' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  (φ : ∀ x, R.A x →+ R'.A x)
  (h : ∀ e : Edge V, ∀ a : R.A e.1,
    φ e.2.1 (R.edgeRho e a) = R'.edgeRho e (φ e.1 a))
  (L : Layout K) (S : Set L.Candidate)
  (hd : atEnds φ K.tgt H.delta = H'.delta)

/-- 定理16.29 の辺条件と式 (11.2) による欠陥の等式から、解の方程式と各平行移動を保つ。 -/
def sendSolutions : Solution H L S ⥤ Solution H' L S where
  obj a := {
    h := sendOne φ L S a.h
    equation := by
      rw [sendOne_val, ← send_d1 φ h, a.equation, map_neg, hd] }
  map {a b} f := {
    b := sendZero φ h L S f.b
    target := by
      change sendOne φ L S b.h = sendOne φ L S a.h + L.d0 R' S (sendZero φ h L S f.b)
      rw [f.target, map_add]
      exact congrArg (sendOne φ L S a.h + ·) (Subtype.ext (send_d0 φ h f.b.val)) }
  map_id _ := Translation.ext (map_zero _)
  map_comp f g := Translation.ext (map_add _ f.b g.b)

/-- 定理16.29 の欠陥を保つ比較を、定理11.5 の復元により実修復と全再同定に作用させる。 -/
def sendRepairs : Repair H L S ⥤ Repair H' L S :=
  solveFunctor H L S ⋙ sendSolutions φ h L S hd ⋙ realizeFunctor H' L S

/-- 定理16.29 の `sendRepairs` を辺で読む。定理11.5 の復元により補正は比較の次数1に一致する。 -/
theorem solve_edge (a : Repair H L S) :
    ((sendRepairs φ h L S hd).obj a).solve.h = sendOne φ L S a.solve.h :=
  congrArg Solution.h ((sendSolutions φ h L S hd).obj a.solve).solve_realize

/-- 定理16.29 の `sendRepairs` を頂点で読む。辺条件から定めた次数0が各再同定の像を与える。 -/
theorem solve_vertex {a b : Repair H L S} (g : a ⟶ b) :
    ((sendRepairs φ h L S hd).map g).translate.b = sendZero φ h L S g.translate.b := rfl

end SHIGURE.Ariadne.Integral
