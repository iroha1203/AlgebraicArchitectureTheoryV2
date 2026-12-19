import Formal.SHIGURE.Part5.Operations.GraphTreeSum
import Formal.SHIGURE.Part5.Operations.GraphCycleSum

/-!
# 定理16.13　全域木から全辺への補正式の拡張

## Implementation notes

木外の辺を始点から終点へたどり、全域森の中の道で始点へ戻る。
この道を元のグラフに移すとき `Walk.edges_mapLe_eq_edges` で辺を追跡する。
これにより単純閉路の和だけを用いて補正式を導ける。根からの二道をそのまま
つなぐ方法では、共通部分を重複して通るため単純性が保証されない。
-/

open SimpleGraph
universe u v

namespace SHIGURE.Diagnostic.Operation

variable {V : Type u} (G : SimpleGraph V) {x y : V}

/-- 定理16.13 で木外の辺を含む単純閉路を作る `forest` の補題。
帰り道の存在は `forest_reachable_eq`、行きの辺を通らないことは木外の仮定による。 -/
theorem exists_isCycle_of_not_forest_adj (h : G.Adj x y) (ht : ¬ (forest G).Adj x y) :
    ∃ p : G.Walk y x, (Walk.cons h p).IsCycle ∧
      ∀ u v, s(u, v) ∈ p.edges → (forest G).Adj u v := by
  have hr : (forest G).Reachable y x := by
    rw [forest_reachable_eq]
    exact h.symm.reachable
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hm : ∀ u v, s(u, v) ∈ (p.mapLe (forest_le G)).edges → (forest G).Adj u v := by
    rw [Walk.edges_mapLe_eq_edges]
    exact fun _ _ he => p.adj_of_mem_edges he
  refine ⟨p.mapLe (forest_le G), ?_, hm⟩
  exact Path.cons_isCycle ⟨_, Walk.IsPath.mapLe (forest_le G) hp⟩ h (mt (hm x y) ht)

/-- 定理16.13 の全辺での補正式を与える `treeSum` の補題。
構成16.12 の反対称性は `weight_swap`、各ラベルの閉路和の消滅は
`int_walkSum_eq_zero_of_isCycle` で得る。加法可換群には整数と実際の係数群を取れる。 -/
theorem treeSum_sub_of_cycle_sum_zero {A : Type v} [AddCommGroup A] (w : V → V → A)
    (hw : ∀ u v, w v u = -w u v)
    (hc : ∀ {u : V} {p : G.Walk u u}, p.IsCycle → walkSum w p = 0)
    (h : G.Adj x y) : treeSum G w y - treeSum G w x = w x y := by
  by_cases ht : (forest G).Adj x y
  · exact treeSum_sub_of_forest_adj G w hw ht
  obtain ⟨p, hp, hm⟩ := exists_isCycle_of_not_forest_adj G h ht
  have hs := walkSum_eq_sub_of_mem_edges w (treeSum G w) p
    (fun u v he => (treeSum_sub_of_forest_adj G w hw (hm u v he)).symm)
  have hz := hc hp
  rw [walkSum_cons, hs, ← neg_sub, ← sub_eq_add_neg, sub_eq_zero] at hz
  exact hz.symm

/-- 定理16.13 の各ラベルで整数補正 `treeSum` が全辺の不一致を消す。
反対称性は構成16.12 の逆遷移から、非橋辺上の有理ポテンシャル差は定理16.13 の
可視性と診断類の零性から得る。 -/
theorem int_treeSum_sub_of_nonbridge (w : V → V → ℤ) (hw : ∀ u v, w v u = -w u v)
    (b : V → ℚ) (hb : ∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v) → (w u v : ℚ) = b v - b u)
    (h : G.Adj x y) : treeSum G w y - treeSum G w x = w x y :=
  treeSum_sub_of_cycle_sum_zero G w hw (fun hp => int_walkSum_eq_zero_of_isCycle w b hb hp) h

end SHIGURE.Diagnostic.Operation
