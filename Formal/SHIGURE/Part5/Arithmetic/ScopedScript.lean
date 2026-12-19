import Formal.SHIGURE.Part5.Arithmetic.ScopedPath

/-!
# 構成16.28　面書換え列の整数和と二次微分の行表示

## Implementation notes

構成11.2 の書換え列をそのまま使う。同じ面でも出現ごとに後経路が異なるため、
面ごとの出現回数にまとめると輸送を復元できない。各出現で後経路の行列を掛け、
向きに応じた符号を付けてから、共通の終点の整数座標で加える。
-/

open CategoryTheory Module Quiver
open scoped Matrix
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (H : Frame K R) (r : V → ℕ) (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x))
  {x y : V} {a z : Path x y}

/-- 構成16.28 の頂点基底で、構成11.2 の面書換え一歩の符号付き重みを計算する。 -/
def stepWeight (c : R.C2 K) : Step K.toFaces a z → (Fin (r y) → ℤ)
  | .positive f _ w => rhoMatrix H r b w *ᵥ (b (K.tgt f)).equivFun (c f)
  | .negative f _ w => -(rhoMatrix H r b w *ᵥ (b (K.tgt f)).equivFun (c f))

/-- 構成16.28 の `stepWeight` の座標公式。式 (11.1) の輸送を両向きの書換えに使う。 -/
theorem stepWeight_eq (c : R.C2 K) (e : Step K.toFaces a z) :
    stepWeight H r b c e = (b y).equivFun (Frame.weight R (K := K) c e) := by
  cases e with
  | positive f _ w => exact rhoMatrix_mulVec H r b w (c f)
  | negative f _ w => rw [stepWeight, Frame.weight, map_neg, rhoMatrix_mulVec]

/-- 構成16.28 の整数基底における構成11.2 の和 `P_γ(c)`。空列は零を与える。 -/
def scriptSum (c : R.C2 K) : ∀ {z : Path x y}, Script K.toFaces a z → (Fin (r y) → ℤ)
  | _, @Path.nil _ .(K.toFaces.steps x y) _ => 0
  | _, @Path.cons _ .(K.toFaces.steps x y) _ _ _ l e => scriptSum c l + stepWeight H r b c e

/-- 構成16.28 の `scriptSum` の座標公式。構成11.2 の有限列に沿って加法性を適用する。 -/
theorem scriptSum_eq (c : R.C2 K) (l : Script K.toFaces a z) :
    scriptSum H r b c l = (b y).equivFun (Frame.sum R l c) := by
  rw [Frame.sum_apply]
  induction l with
  | nil => rw [scriptSum, Frame.total, map_zero]
  | cons l e ih => rw [scriptSum, Frame.total, map_add, ih, stepWeight_eq]

/-- 構成16.28 の二次微分の各 3-セルでの行表示。式 (11.4) の固定条件を満たす
面コチェインについて、構成11.2 の上側と下側の書換え列の整数和を引く。 -/
theorem face_row (L : Layout K) (S : Set L.Candidate) (c : (complex L H S).X 2) (g : K.G) :
    (b (K.finish g)).equivFun ((triples L H S (((complex L H S).d 2 3).hom c)).val g) =
      scriptSum H r b (faces L H S c).val (K.upper g) -
        scriptSum H r b (faces L H S c).val (K.lower g) := by
  rw [d2_apply, Layout.d2_val, Selection.d2_apply, map_sub, scriptSum_eq, scriptSum_eq]

end SHIGURE.Ariadne.Integral
