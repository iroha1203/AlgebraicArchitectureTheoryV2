import Formal.SHIGURE.Part5.Geometry.IndicatorCells

/-!
# 補題D.2　各 Source の評価と周期が残る条件

## Implementation notes

値を実現した Source だけをラベルに使う。全支持の読み出しに一致するときは
どの閉路辺の値とも無関係に全二次元骨格が見える。この場合は周期の座標を取らない。
-/

universe v
noncomputable section
namespace SHIGURE.Diagnostic.Indicator

variable {r : ℕ} {W : Type v} (a : Source r → W)

/-- 補題D.2 で評価する式は一つ。 -/
abbrev readings (_ : Unit) := a

/-- 補題D.2 の定義16.1 の入力。頂点交差による支持を用いる。 -/
abbrev diagram := Scalar.input (readings a) (support r) (mono r)

/-- 補題D.2 の実現値のラベル。 -/
abbrev Value := Label (Scalar.data (readings a)).value

/-- 補題D.2 のラベルが全支持を含まず全閉路辺を含む条件。 -/
def Active (i : Value a) : Prop :=
  i.2.val ≠ a none ∧ ∀ j, a (some j) = i.2.val

/-- 補題D.2 のセル可視性を実際にその値を返す Source の存在に戻す。 -/
theorem seen_iff (i : Value a) (V : Set (Source r)) :
    (∃ s ∈ V, s ∈ labelSet (Scalar.data (readings a)).value
      (diagram a).q (diagram a).surj i) ↔ ∃ s ∈ V, a s = i.2.val :=
  (diagram a).visible_iff i V

/-- 補題D.2 の読み出し。辺 0 を零にし、辺 1 から順に零条件を配置する。 -/
def read {R : Type v} [Zero R] (g : Fin r → R) (h : R) : Source r → R
  | none => h
  | some j => if h : 0 < j.val ∧ j.val ≤ r then g ⟨j.val - 1, by omega⟩ else 0

/-- 補題D.2 の全支持の値。 -/
theorem read_none [Zero W] (g : Fin r → W) (h : W) : read g h none = h := rfl

/-- 補題D.2 の任意の閉路辺の読み出し。条件を置かない余った辺でも零を返す。 -/
theorem read_some [Zero W] (g : Fin r → W) (h : W) (j : Vertex r) :
    read g h (some j) =
      if p : 0 < j.val ∧ j.val ≤ r then g ⟨j.val - 1, by omega⟩ else 0 := rfl

/-- 補題D.2 の最初の辺に割り当てた零。 -/
theorem read_zero [Zero W] (g : Fin r → W) (h : W) : read g h (some 0) = 0 := by
  simp [read]

/-- 補題D.2 の零条件を順に回収する。 -/
theorem read_succ [Zero W] (g : Fin r → W) (h : W) (j : Fin r) :
    read g h (some ⟨j.val + 1, by unfold count; omega⟩) = g j := by
  simp [read, j.isLt]

end SHIGURE.Diagnostic.Indicator
