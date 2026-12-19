import Formal.SHIGURE.Part5.Operations.Graph
import Mathlib.Algebra.Group.Basic

/-!
# 構成16.12　グラフの辺をたどる向きと不一致の符号

## Implementation notes

定理16.13 で道に沿って加える値は、定義16.1 の辺の向きと進行方向が一致すれば
`g e`、逆なら `-g e` である。無向辺 `Sym2 K.V` だけでは進行方向が分からないため、
頂点の順序対で評価し、辺のない所は零で延長する。単純性により元の辺の選択には
依存しない。構成16.12 の係数群と定理16.13 の各整数座標で同じ規約を使えるよう、
係数には加法可換群の構造だけを使う。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Operation

variable (K : Cells.{u}) (h : Simple K) {A : Type v} [AddCommGroup A]
include h

/-- 構成16.12 の単純グラフで、隣接する二頂点から元の辺と進行方向を得る
`adj_iff` の補題。 -/
theorem exists_edge_of_adj {x y : K.V} (hxy : (graph K).Adj x y) :
    ∃ e, (K.s e = x ∧ K.t e = y) ∨ (K.s e = y ∧ K.t e = x) := by
  obtain ⟨e, he⟩ := (adj_iff K h x y).mp hxy
  exact ⟨e, Sym2.eq_iff.mp he⟩

/-- 構成16.12 の逆遷移の規約に従って加法可換群値の辺データを読む。 -/
def weight (g : K.E → A) (x y : K.V) : A := by
  classical
  exact if he : ∃ e, ends K e = s(x, y) then
    if K.s he.choose = x then g he.choose else -g he.choose
  else 0

variable (g : K.E → A)

/-- 構成16.12 の単純性から、正向きの `weight` は元の辺値を回収する。 -/
theorem weight_forward (e : K.E) : weight K g (K.s e) (K.t e) = g e := by
  classical
  have he : ∃ f, ends K f = s(K.s e, K.t e) := ⟨e, rfl⟩
  have hchoose : he.choose = e := h.unique he.choose_spec
  rw [weight, dif_pos he, hchoose, if_pos rfl]

/-- 構成16.12 の単純性から、逆向きの `weight` は元の辺値の加法逆元になる。 -/
theorem weight_reverse (e : K.E) : weight K g (K.t e) (K.s e) = -g e := by
  classical
  have he : ∃ f, ends K f = s(K.t e, K.s e) := ⟨e, Sym2.eq_swap⟩
  have hchoose : he.choose = e := h.unique (he.choose_spec.trans Sym2.eq_swap)
  rw [weight, dif_pos he, hchoose, if_neg (h.distinct e)]

/-- 構成16.12 の単純グラフで非隣接の頂点対における `weight` の延長値。 -/
theorem weight_of_not_adj {x y : K.V} (hxy : ¬(graph K).Adj x y) :
    weight K g x y = 0 := by
  classical
  rw [weight, dif_neg (mt (adj_iff K h x y).mpr hxy)]

/-- 定理16.13 の道の反転に用いる `weight` の反対称性。構成16.12 の単純性を使う。 -/
theorem weight_swap (x y : K.V) : weight K g y x = -weight K g x y := by
  by_cases hxy : (graph K).Adj x y
  · obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edge_of_adj K h hxy
    · rw [weight_forward K h, weight_reverse K h]
    · rw [weight_forward K h, weight_reverse K h, neg_neg]
  · rw [weight_of_not_adj K h g hxy, weight_of_not_adj K h g (fun hyx => hxy hyx.symm),
      neg_zero]

end SHIGURE.Diagnostic.Operation
