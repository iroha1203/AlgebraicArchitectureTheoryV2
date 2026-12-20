import Formal.SHIGURE.Part5.Diagnostics.CellMapComp
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# 構成20.8　端点差の余核と比較の座標式

## Implementation notes

定義16.1 の微分をそのまま使い、`Submodule.mapQ` で零次微分の余核に写像を誘導する。
この表示が H¹ となるのは面のない場合である。命題16.2 の自由チェインの双対を
有限計算で直接評価するには扱いにくいため、一次成分はセルを一つずつ評価する。
-/

namespace SHIGURE.Coarsening

open Diagnostic

universe u

variable {K L N : Cells.{u}}

/-- 構成20.8 の零次微分の余核。面のある一般のセル系でも余核として使用できる。 -/
abbrev Coker (K : Cells.{u}) := (K.E → ℚ) ⧸ LinearMap.range (K.d0 ℚ)

/-- 余核の標準射。構成20.8 の面のないグラフでは一次の類を取る。 -/
noncomputable def classOf (K : Cells.{u}) : (K.E → ℚ) →ₗ[ℚ] Coker K :=
  (LinearMap.range (K.d0 ℚ)).mkQ

/-- `classOf` による代表の存在。 -/
theorem classOf_surjective (K : Cells.{u}) : Function.Surjective (classOf K) :=
  Submodule.mkQ_surjective _

/-- `classOf` による零性判定は頂点関数の存在と同値。 -/
theorem classOf_zero (x : K.E → ℚ) : classOf K x = 0 ↔ ∃ f, K.d0 ℚ f = x :=
  Submodule.Quotient.mk_eq_zero _

/-- 同じ類の二つの代表の差の特徴づけ。 -/
theorem classOf_eq (x y : K.E → ℚ) :
    classOf K x = classOf K y ↔ ∃ f, K.d0 ℚ f = x - y := by
  rw [← sub_eq_zero, ← map_sub, classOf_zero]

/-- 構成20.8 の辺が一つもない場合の消滅。 -/
theorem coker_subsingleton (h : IsEmpty K.E) : Subsingleton (Coker K) := by
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := classOf_surjective K x
  obtain ⟨b, rfl⟩ := classOf_surjective K y
  exact congrArg (classOf K) (funext fun i => (h.false i).elim)

variable (m : CellMap K L)

/-- 式 (20.4) の一次成分。退化した辺では零、他の辺では商辺の値を読む。 -/
def pullEdge : (L.E → ℚ) →ₗ[ℚ] (K.E → ℚ) where
  toFun z e := ((m.e e).map z).getD 0
  map_add' x y := by
    funext e
    cases h : m.e e <;> simp [h]
  map_smul' c z := by
    funext e
    cases h : m.e e <;> simp [h]

/-- `pullEdge` の一辺での計算。 -/
theorem pullEdge_apply (z : L.E → ℚ) (e : K.E) :
    pullEdge m z e = ((m.e e).map z).getD 0 := rfl

/-- 命題16.2 の端点条件から式 (20.4) と微分の可換性を直接計算する。 -/
theorem pullEdge_d0 (hm : m.Compatible) (x : L.V → ℚ) :
    pullEdge m (L.d0 ℚ x) = K.d0 ℚ (x ∘ m.v) := by
  funext e
  rw [pullEdge_apply, Cells.d0_apply]
  cases h : m.e e with
  | none => simp only [Option.map_none, Option.getD_none, Function.comp_apply, hm.collapse e h,
      sub_self]
  | some b =>
    obtain ⟨hs, ht⟩ := hm.edge e b h
    simp only [Option.map_some, Option.getD_some, Cells.d0_apply, Function.comp_apply, hs, ht]

/-- 構成20.8 の余核上に誘導された線形写像。 -/
noncomputable def induced (hm : m.Compatible) : Coker L →ₗ[ℚ] Coker K :=
  Submodule.mapQ _ _ (pullEdge m) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x ∘ m.v, (pullEdge_d0 m hm x).symm⟩)

/-- `induced` の代表での公式。 -/
theorem induced_classOf (hm : m.Compatible) (z : L.E → ℚ) :
    induced m hm (classOf L z) = classOf K (pullEdge m z) := rfl

/-- 構成20.8 の輸送で使う恒等比較の作用。 -/
theorem induced_identity (K : Cells.{u}) :
    induced (CellMap.identity K) (CellMap.compatible_identity K) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := classOf_surjective K x
  rfl

/-- 構成20.8 の比較を二段階に合成すると余核の写像の順は逆になる。 -/
theorem induced_thenMap (n : CellMap L N) (hm : m.Compatible) (hn : n.Compatible) :
    induced (m.thenMap n) (hm.thenMap hn) = (induced m hm).comp (induced n hn) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := classOf_surjective N x
  rw [LinearMap.comp_apply, induced_classOf, induced_classOf, induced_classOf]
  apply congrArg (classOf K)
  funext e
  rw [pullEdge_apply, CellMap.thenMap_e, pullEdge_apply]
  cases m.e e <;> rfl

/-- 可視セルの名前替えと逆写像の合成が恒等ならば、余核上でも左逆を得る。 -/
theorem induced_inverse (n : CellMap L K) (hm : m.Compatible) (hn : n.Compatible)
    (h : m.thenMap n = CellMap.identity K) :
    Function.LeftInverse (induced m hm) (induced n hn) := by
  intro x
  change ((induced m hm).comp (induced n hn)) x = x
  rw [← induced_thenMap]
  have hh : ∀ (p : CellMap K K) (hp : p.Compatible), p = CellMap.identity K →
      induced p hp x = x := by
    rintro _ hp rfl
    rw [induced_identity]
    rfl
  exact hh _ _ h

/-- 可視部分系で互いに逆のセル対応は、余核の同型を与える。 -/
theorem induced_bijective (n : CellMap L K) (hm : m.Compatible) (hn : n.Compatible)
    (h : m.thenMap n = CellMap.identity K) (k : n.thenMap m = CellMap.identity L) :
    Function.Bijective (induced m hm) :=
  ⟨(induced_inverse n m hn hm k).injective, (induced_inverse m n hm hn h).surjective⟩

end SHIGURE.Coarsening
