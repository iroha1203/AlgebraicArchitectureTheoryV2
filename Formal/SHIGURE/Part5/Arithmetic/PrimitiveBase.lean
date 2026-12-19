import Formal.SHIGURE.Part5.Arithmetic.PrimitiveComparison
import Formal.SHIGURE.Part4.Ariadne.TowerRepairRead

/-!
# 定理16.29　基準操作と面比較を送る場合

## Implementation notes

第11章の塔の比較から、基準操作の保存と面比較の保存だけを切り出す。前者から経路と式 (11.1) を運び、後者を加えて初めて式 (11.2) を使う。指定欠陥を保たない比較も複体の比較を与えるため、二つの段階を区別する。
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

include hb in
/-- 定理16.29 の経路の基準操作。各辺での保存 hb を順に適用する。 -/
theorem base_path (l : Path x y) : send T (R.path l) = R'.path l := by
  induction l with
  | nil => exact send_id T _
  | cons a e ih =>
    change send T (R.path a ≫ R.base ⟨_,_,e⟩) = R'.path a ≫ R'.base ⟨_,_,e⟩
    rw [send_comp, ih, hb]

include hb in
/-- 定理16.29 の辺条件。基準操作の保存 hb から式 (11.1) の一意性で得る。 -/
theorem base_edge (e : Edge V) (a : R.A e.1) :
    phi T R R' e.2.1 (R.edgeRho e a) = R'.edgeRho e (phi T R R' e.1 a) := by
  apply R'.rho_unique (a := e.2.2.toPath)
  have he := congrArg (send T (x := e.1) (y := e.2.1)) (R.rho_spec e.2.2.toPath a)
  simpa only [send_comp, base_path hb, send_act T (R' := R')] using he

include hb hc in
/-- 定理16.29 の指定欠陥の保存。基準操作と面比較を送ると式 (11.2) の値も移る。 -/
theorem base_defect :
    atEnds (phi T R R') K.tgt H.delta = H'.delta := by
  funext f
  apply H'.delta_unique
  have he := congrArg (send T (x := K.src f) (y := K.tgt f)) (H.delta_spec f)
  simpa only [atEnds_apply, send_comp, base_path hb, hc, send_act T (R' := R')] using he

include hb in
/-- 定理16.29 で式 (11.1) の修正作用を送る。基準操作の保存だけで成立する。 -/
theorem base_adjusted (c : R.C1) (e : Edge V) :
    send T (R.adjusted c e) = R'.adjusted
      (atEnds (phi T R R') (fun d : Edge V => d.2.1) c) e := by
  rw [Selection.adjusted, send_comp, hb, send_act T (R' := R')]
  rfl

end SHIGURE.Ariadne.Integral
