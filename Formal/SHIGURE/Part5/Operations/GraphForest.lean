import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# 定理16.13　整数補正のための全域木と根

## Implementation notes

構成16.12 の単純グラフについて、全ラベルで共通の全域森を選ぶ。
成分ごとに頂点型を変えると道和のたびに元の頂点へ戻す必要があるため、
mathlib の全域森を元の頂点型上で取り、各成分への制限が木であることを示す。
根は連結成分から選ぶ。頂点ごとに独立に選ぶと隣接点の道の始点が揃わない。
この選択にはグラフの有限性も連結性も要らず、孤立点や空グラフも扱える。
-/

open SimpleGraph

noncomputable section
namespace SHIGURE.Diagnostic.Operation

variable {V : Type*} (G : SimpleGraph V)

/-- 定理16.13 の各成分の全域木をまとめた森。構成16.12 のグラフだけから選ぶ。 -/
def forest : SimpleGraph V :=
  (exists_isAcyclic_reachable_eq_le (G := G)).choose

/-- 定理16.13 の木辺を構成16.12 の辺として読むための `forest` の包含。 -/
theorem forest_le : forest G ≤ G :=
  (exists_isAcyclic_reachable_eq_le (G := G)).choose_spec.1

/-- 定理16.13 の木の道の一意性に使う非巡回性。全域森の選択から従う。 -/
theorem forest_isAcyclic : (forest G).IsAcyclic :=
  (exists_isAcyclic_reachable_eq_le (G := G)).choose_spec.2.1

/-- 定理16.13 の木外の辺の両端も全域森で結べる。全域森の選択による。 -/
theorem forest_reachable_eq : (forest G).Reachable = G.Reachable :=
  (exists_isAcyclic_reachable_eq_le (G := G)).choose_spec.2.2

/-- 定理16.13 の全域木。構成16.12 の元の各成分の全頂点に森を制限すると木になる。 -/
theorem forest_isTree (c : G.ConnectedComponent) : ((forest G).induce c.supp).IsTree := by
  refine ConnectedComponent.ind ?_ c
  intro v
  have hs : (G.connectedComponentMk v).supp = ((forest G).connectedComponentMk v).supp := by
    ext w
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq, ConnectedComponent.eq, forest_reachable_eq]
  rw [hs]
  exact (forest_isAcyclic G).isTree_connectedComponent ((forest G).connectedComponentMk v)

/-- 定理16.13 の頂点 `v` の成分の根。成分の非空性は mathlib の `nonempty_supp` による。 -/
def root (v : V) : V :=
  (G.connectedComponentMk v).nonempty_supp.choose

/-- 定理16.13 の根が元の頂点と同じ成分に属することは `root` の選択から従う。 -/
theorem root_reachable (v : V) : G.Reachable (root G v) v :=
  ConnectedComponent.exact (G.connectedComponentMk v).nonempty_supp.choose_spec

/-- 定理16.13 の成分内で根を揃える補題。木辺では包含と隣接性から到達性を得る。 -/
theorem root_eq_of_reachable {v w : V} (h : G.Reachable v w) : root G v = root G w :=
  congrArg (fun c : G.ConnectedComponent => c.nonempty_supp.choose) (ConnectedComponent.sound h)

/-- 定理16.13 で根の補正を計算するための `root` の冪等性。同じ成分内での選択による。 -/
theorem root_root (v : V) : root G (root G v) = root G v :=
  root_eq_of_reachable G (root_reachable G v)

/-- 定理16.13 の整数和を取る根からの道。到達性は全域森と元のグラフで一致する。 -/
def branch (v : V) : (forest G).Path (root G v) v :=
  let h : (forest G).Reachable (root G v) v := by
    rw [forest_reachable_eq]
    exact root_reachable G v
  ⟨h.exists_isPath.choose, h.exists_isPath.choose_spec⟩

/-- 定理16.13 で根までの道和は空和になる。`root_root` で始点を揃えた後の道の式。 -/
theorem branch_root (v : V) :
    (branch G (root G v)).val.copy (root_root G v) rfl = Walk.nil := by
  have hp := (Walk.isPath_copy _ (root_root G v) rfl).mpr (branch G (root G v)).isPath
  exact Subtype.mk.inj (Path.loop_eq ⟨_, hp⟩)

end SHIGURE.Diagnostic.Operation
