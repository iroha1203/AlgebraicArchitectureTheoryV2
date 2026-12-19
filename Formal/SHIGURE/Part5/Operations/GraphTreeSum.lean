import Formal.SHIGURE.Part5.Operations.GraphSum

/-!
# 定理16.13　各成分の根からの道和による頂点補正

## Implementation notes

定理16.13 の整数補正を、構成16.12 の係数群でも各整数座標でも使えるように
加法可換群値の道和として定義する。頂点ごとに道を選び直すと木外の辺を通る
可能性があるため、全域森の中で選んだ `branch` だけを使う。
各木辺では、根から両端への二つの道の一方が他方にその辺を付け足した形になる。
この段階では閉路の和について仮定を要しない。
-/

open SimpleGraph
universe u v

noncomputable section
namespace SHIGURE.Diagnostic.Operation

variable {V : Type u} (G : SimpleGraph V) {A : Type v} [AddCommGroup A] (w : V → V → A)

/-- 定理16.13 の頂点補正。各ラベルでは `w` に不一致の向き付き整数座標を使う。 -/
def treeSum (x : V) : A := walkSum w (branch G x).val

/-- 定理16.13 で根の等式に沿って道の始点を揃えるための `walkSum` の補題。
端点の書き換えは道の各辺を保つ。 -/
theorem walkSum_copy {G : SimpleGraph V} {x y x' y' : V} (p : G.Walk x y)
    (hx : x = x') (hy : y = y') : walkSum w (p.copy hx hy) = walkSum w p := by
  cases hx
  cases hy
  rfl

/-- 定理16.13 の根での正規化。全域森での道の一意性から得た `branch_root` を使う。 -/
theorem treeSum_root (x : V) : treeSum G w (root G x) = 0 := by
  rw [treeSum, ← walkSum_copy w _ (root_root G x) rfl, branch_root, walkSum_nil]

/-- 定理16.13 の木辺の計算に使う `walkSum` の補題。`branch` の始点を揃えて適用する。
非巡回性は全域森の選択から、反対称性は構成16.12 の逆遷移の規約から従う。 -/
private theorem walkSum_sub_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hw : ∀ x y, w y x = -w x y) {r x y : V} {p : G.Walk r x} {q : G.Walk r y}
    (hp : p.IsPath) (hq : q.IsPath) (h : G.Adj x y) :
    walkSum w q - walkSum w p = w x y := by
  by_cases hx : x ∈ q.support
  · rw [hG.path_concat hp hq h hx, walkSum_concat, add_sub_cancel_left]
  · have hy := hG.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq h hx
    rw [hG.path_concat hq hp h.symm hy, walkSum_concat, hw x y, ← sub_eq_add_neg,
      sub_sub_cancel]

/-- 定理16.13 の全域木の辺で `dn = g` を与える `treeSum` の補題。
木辺の両端は同じ成分に属し、構成16.12 の辺値の反対称性は `weight_swap` で得られる。 -/
theorem treeSum_sub_of_forest_adj (hw : ∀ x y, w y x = -w x y) {x y : V}
    (h : (forest G).Adj x y) : treeSum G w y - treeSum G w x = w x y := by
  have hr := root_eq_of_reachable G (forest_le G h).reachable
  rw [treeSum, treeSum, ← walkSum_copy w (branch G x).val hr rfl]
  exact walkSum_sub_of_isAcyclic w (forest_isAcyclic G) hw
    ((Walk.isPath_copy _ hr rfl).mpr (branch G x).isPath) (branch G y).isPath h

end SHIGURE.Diagnostic.Operation
