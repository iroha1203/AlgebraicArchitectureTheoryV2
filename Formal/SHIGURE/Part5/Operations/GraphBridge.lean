import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# 定理16.13　橋と連結成分数

## Implementation notes

本文の橋の判定を `Nat.card` で表し、閉路の議論で使う mathlib の `IsBridge` と比較する。
構成16.12 のグラフは非連結でもよいので、辺を削除したグラフから元のグラフへの
連結成分の全射を使う。橋の両端では異なる成分が同じ成分に写り、非橋辺では
削除後も到達性が保たれるため、この全射は単射になる。
-/

open SimpleGraph

namespace SHIGURE.Diagnostic.Operation

variable {V : Type*} (G : SimpleGraph V)

/-- 定理16.13 の非橋辺を削除しても、元の道の各一歩を迂回できる。
成分の全射の単射性に使う補題で、非橋性と元の到達性だけを使う。 -/
theorem reachable_deleteEdges_of_not_isBridge {e : Sym2 V} (he : ¬ G.IsBridge e)
    {x y : V} (h : G.Reachable x y) : (G.deleteEdges {e}).Reachable x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons x y z hxy _ ih =>
    refine Reachable.trans ?_ ih
    by_cases h : s(x, y) = e
    · subst e
      exact Classical.byContradiction fun hn => he (isBridge_iff.mpr ⟨hxy, hn⟩)
    · exact (deleteEdges_adj.mpr ⟨hxy, h⟩).reachable

/-- 定理16.13 の橋の定義と `SimpleGraph.IsBridge` の同値。
頂点の有限性は構成16.12 による。辺集合への所属は `IsBridge` 自体に含まれる。 -/
theorem isBridge_iff_card_connectedComponent_lt_deleteEdges [Finite V] (e : Sym2 V) :
    G.IsBridge e ↔ Nat.card G.ConnectedComponent <
      Nat.card (G.deleteEdges {e}).ConnectedComponent := by
  constructor
  · induction e using Sym2.ind with
    | _ x y =>
      intro he
      obtain ⟨hxy, hn⟩ := isBridge_iff.mp he
      apply lt_of_not_ge
      intro hle
      have hs := ConnectedComponent.surjective_map_ofLE (G.deleteEdges_le {s(x, y)})
      have hi := (hs.bijective_of_nat_card_le hle).injective
      apply hn
      apply ConnectedComponent.exact
      exact hi (ConnectedComponent.sound hxy.reachable)
  · intro hlt
    by_contra he
    apply hlt.not_ge
    apply Nat.card_le_card_of_injective (ConnectedComponent.map (Hom.ofLE (G.deleteEdges_le {e})))
    intro c d
    refine ConnectedComponent.ind₂ ?_ c d
    intro x y hxy
    exact ConnectedComponent.sound
      (reachable_deleteEdges_of_not_isBridge G he (ConnectedComponent.exact hxy))

end SHIGURE.Diagnostic.Operation
