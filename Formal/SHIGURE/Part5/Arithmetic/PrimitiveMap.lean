import Formal.SHIGURE.Part5.Arithmetic.ScopedDifferential
import Formal.SHIGURE.Part4.Ariadne.TowerNativeData

/-!
# 定理16.29　任意の核の整数写像による経路比較

## Implementation notes

微分との可換性は同じ型付きセル上で辺の核輸送と可換な整数写像から得られる。基準操作と面比較の保存まで要求すると、指定欠陥を使わずに行う複体の比較に余分な条件が付く。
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
  (φ : ∀ x, R.A x →+ R'.A x)

/-- 定理16.29 の頂点ごとの整数写像をセルの終点で評価する。 -/
def atEnds {I : Type*} (t : I → V) :
    (∀ i, R.A (t i)) →+ (∀ i, R'.A (t i)) where
  toFun c i := φ (t i) (c i)
  map_zero' := funext fun i => map_zero (φ (t i))
  map_add' c d := funext fun i => map_add (φ (t i)) (c i) (d i)

/-- 定理16.29 のセル写像の各座標を核の写像に戻す。 -/
theorem atEnds_apply {I : Type*} (t : I → V) (c : ∀ i, R.A (t i)) (i : I) :
    atEnds φ t c i = φ (t i) (c i) := rfl

variable (h : ∀ e : Edge V, ∀ a : R.A e.1,
  φ e.2.1 (R.edgeRho e a) = R'.edgeRho e (φ e.1 a))

include h in
/-- 定理16.29 での輸送の自然性。辺ごとの可換条件 h から経路長で帰納する。 -/
theorem send_rho (l : Path x y) (a : R.A x) :
    φ y (R.rho l a) = R'.rho l (φ x a) := by
  induction l with
  | nil => rw [R.rho_nil, R'.rho_nil]
  | @cons y z l e ih =>
    change φ z (R.rho (l.comp e.toPath) a) = R'.rho (l.comp e.toPath) (φ x a)
    rw [R.rho_comp, R'.rho_comp, ← ih]
    exact h ⟨y,z,e⟩ _

include h in
/-- 定理16.29 の経路和の可換性。末尾の辺の補正もその終点で送る。 -/
theorem send_pathSum (c : R.C1) (l : Path x y) :
    φ y (R.T c l) = R'.T (atEnds φ (fun e : Edge V => e.2.1) c) l := by
  induction l with
  | nil => rw [R.T_nil, R'.T_nil, map_zero]
  | @cons y z l e ih =>
    change φ z (R.T c (l.comp e.toPath)) =
      R'.T (atEnds φ (fun d : Edge V => d.2.1) c) (l.comp e.toPath)
    rw [R.T_comp, R'.T_comp, R.T_edge, R'.T_edge, map_add, send_rho φ h, ih]
    rfl

end SHIGURE.Ariadne.Integral
