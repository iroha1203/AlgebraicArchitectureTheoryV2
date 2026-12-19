import Formal.SHIGURE.Part5.Arithmetic.PrimitiveMap

/-!
# 定理16.29　核の整数写像と 3-セルの微分

## Implementation notes

構成11.2 の書換え列では、同じ面でも出現ごとに後経路と向きが変わる。
各出現の重みに `send_rho` を適用してから終点で和を取る。
構成11.20 の塔の比較を仮定すると基準操作と指定面比較の保存まで要求するため、
ここでは定理16.29 の辺輸送との可換条件だけを使う。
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
  {X : V → E} {Y : V → E'} {x y : V} {a b : Path x y}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  (φ : ∀ x, R.A x →+ R'.A x)
  (h : ∀ e : Edge V, ∀ a : R.A e.1,
    φ e.2.1 (R.edgeRho e a) = R'.edgeRho e (φ e.1 a))

include h

/-- 定理16.29 の辺条件から、構成11.2 の一歩の重み `Frame.weight` を両向きに運ぶ。 -/
theorem send_weight (c : R.C2 K) (e : Step K.toFaces a b) :
    φ y (Frame.weight R (K := K) c e) =
      Frame.weight R' (K := K) (atEnds φ K.tgt c) e := by
  cases e with
  | positive f _ w => exact send_rho φ h w (c f)
  | negative f _ w =>
    rw [Frame.weight, Frame.weight, map_neg]
    exact congrArg Neg.neg (send_rho φ h w (c f))

/-- 定理16.29 の核写像の加法性と辺条件を使い、構成11.2 の `Frame.sum` を列の長さで帰納する。 -/
theorem send_scriptSum (c : R.C2 K) (l : Script K.toFaces a b) :
    φ y (Frame.sum R l c) = Frame.sum R' l (atEnds φ K.tgt c) := by
  rw [Frame.sum_apply, Frame.sum_apply]
  induction l with
  | nil => exact map_zero (φ y)
  | cons _ e ih => rw [Frame.total, Frame.total, map_add, ih, send_weight φ h c e]

/-- 定理16.29 の比較の次数 2 での可換性。同じ型付きセル上の辺条件から、
各 3-セルの上下の書換え列の差を取って `Selection.d2` と比較する。 -/
theorem send_d2 (K : Cells.{u,v,s,r} V) (c : R.C2 K) :
    atEnds φ K.finish (R.d2 K c) = R'.d2 K (atEnds φ K.tgt c) := by
  funext g
  rw [atEnds_apply, Selection.d2_apply, Selection.d2_apply, map_sub,
    send_scriptSum φ h c (K.upper g), send_scriptSum φ h c (K.lower g)]

end SHIGURE.Ariadne.Integral
