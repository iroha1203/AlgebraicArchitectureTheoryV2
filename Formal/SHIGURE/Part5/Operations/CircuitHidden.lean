import Formal.SHIGURE.Part5.Operations.GraphTestReflect

/-!
# 例16.14　辺 01 が見えない三角形

## Implementation notes

構成16.2a の三角形とその reading を保ち、定義16.1 の一般支持で辺 01 の支持だけを
空にする。頂点支持から交差で生成すると三辺すべてが可視になる。
実際のグラフには辺 01 が残るので、全支持の例と同じ遷移と指定障害を使える。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation.Circuit
open Triangle

/-- 例16.14 の第三の入力。構成16.2a の頂点支持は全体で、面がないため
辺 01 を不可視にしても下位セルへの包含が成り立つ。 -/
def hidden : Input data cells PUnit.{1} :=
  { input with
    support := { input.support with e := fun e _ => e ≠ (0 : Fin 3) }
    mono := {
      src := fun _ => Set.subset_univ _
      tgt := fun _ => Set.subset_univ _
      first := fun x => Empty.elim x
      middle := fun x => Empty.elim x
      last := fun x => Empty.elim x } }

/-- 例16.14 の支持の確認。三頂点の可視性は構成16.2a の入力から引き継ぐ。 -/
theorem hidden_vertex_visible (a : Label data.value) (v : cells.V) :
    ∃ i : (hidden.visible a).V, i.val = v :=
  ⟨vertex a v, rfl⟩

/-- 例16.14 の支持の確認。構成16.2a で各辺を支えた入力を辺 12、20 に使う。 -/
theorem hidden_edge_visible_iff (a : Label data.value) (e : cells.E) :
    (∃ i : (hidden.visible a).E, i.val = e) ↔ e ≠ (0 : Fin 3) := by
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨_, he, _⟩ := i.property
    exact he
  · intro he
    obtain ⟨t, _, ht⟩ := (edge a e).property
    exact ⟨⟨e, t, he, ht⟩, rfl⟩

/-- 例16.14 の辺 01 は非橋辺。三角形の単純性により、削除後も辺 20、12 を
逆向きに通って 0 から 1 に到達できる。 -/
theorem not_isBridge_zero : ¬ (graph cells).IsBridge (ends cells (0 : Fin 3)) := by
  let G := (graph cells).deleteEdges {ends cells (0 : Fin 3)}
  have kept (e : Fin 3) (he : e ≠ 0) : G.Adj (cells.s e) (cells.t e) :=
    SimpleGraph.deleteEdges_adj.mpr
      ⟨adjacent cells triangle_simple e, fun h => he (triangle_simple.unique h)⟩
  intro hb
  exact (SimpleGraph.isBridge_iff.mp hb).2
    ((kept 2 (by decide)).symm.reachable.trans (kept 1 (by decide)).symm.reachable)

/-- 例16.14 で定理16.13 の非橋辺可視性が破れる。唯一のラベルと辺 01 が反例。 -/
theorem hidden_not_visible :
    ¬ ∀ f : cells.E, ¬ (graph cells).IsBridge (ends cells f) →
      ∀ a : Label data.value, ∃ i : (hidden.visible a).E, i.val = f := by
  intro hv
  exact (hidden_edge_visible_iff Triangle.label (0 : Fin 3)).mp
    (hv _ not_isBridge_zero Triangle.label) rfl

/-- 例16.14 の第三の主張。第一の遷移と零状態で、可視辺上の不一致は零となる。
実際の障害の非零性は同じ三角形での `obstruction_pulse` による。 -/
theorem hidden_pulse :
    diag hidden preserves ℚ triangle_simple pulse 0 = 0 ∧
      obstruction cells noneRelated pulse 0 ≠ 0 := by
  refine ⟨(diag_zero_iff hidden preserves ℚ pulse 0 triangle_simple).mpr ⟨0, ?_⟩,
    obstruction_pulse⟩
  intro a e
  have he := (hidden_edge_visible_iff a e.val).mp ⟨e, rfl⟩
  have hp : pulse e.val = 0 := if_neg he
  simp only [mismatch_zero, hp, map_zero, Pi.zero_apply, Int.cast_zero, sub_self]

end SHIGURE.Diagnostic.Operation.Circuit
