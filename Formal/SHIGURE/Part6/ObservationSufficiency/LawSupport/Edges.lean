import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Supports

/-!
# 定理20.14　可視グラフ上の頂点、辺と端点差

## Implementation notes

範囲に属することを証明してからセルの部分型を作る。この表示だと、頂点原始元を
可視グラフに制限した後も辺ごとの端点差の計算で等式を証明できる。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
variable {k : ℕ} {closed : Bool} {A : Set (C k)} (i : C k)

/-- 定理20.14 の可視頂点 v_i。 -/
def vertexV (closed : Bool) (hi : i ∈ A) : (fine closed A).V :=
  ⟨v i, (visible_v A i).mpr hi⟩

/-- 定理20.14 の可視頂点 w_i。 -/
def vertexW (closed : Bool) (hi : i ∈ A ∨ i + 1 ∈ A) : (fine closed A).V :=
  ⟨w i, (visible_w A i).mpr hi⟩

/-- 定理20.14 の可視辺 a_i。道側では非零の添字に限る。 -/
def edgeA (hi : i ∈ A) (h : closed = true ∨ i ≠ 0) : (fine closed A).E :=
  ⟨a i h, (visible_a A i h).mpr hi⟩

/-- 定理20.14 の可視辺 b_i。 -/
def edgeB (closed : Bool) (hi : i + 1 ∈ A) : (fine closed A).E :=
  ⟨b closed i, (visible_b A i closed).mpr hi⟩

/-- 定理20.14 の可視辺は上の表示で尽くされる。 -/
theorem visible_cases (e : (fine closed A).E) :
    (∃ i hi h, e = edgeA i hi h) ∨ ∃ i hi, e = edgeB i closed hi := by
  obtain ⟨e, he⟩ := e
  rcases edge_cases e with ⟨j, h, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨j, (visible_a A j h).mp he, h, rfl⟩
  · exact Or.inr ⟨j, (visible_b A j closed).mp he, rfl⟩

/-- 定理20.14 の可視頂点は v と w に分かれる。 -/
theorem vertex_cases (x : (fine closed A).V) :
    (∃ i hi, x = vertexV i closed hi) ∨ ∃ i hi, x = vertexW i closed hi := by
  obtain ⟨⟨i, t⟩, h⟩ := x
  cases t
  · exact Or.inl ⟨i, (visible_v A i).mp h, rfl⟩
  · exact Or.inr ⟨i, (visible_w A i).mp h, rfl⟩

variable {Λ : Type r} [Field Λ]

/-- 可視な a_i での微分は w_i と v_i の値の差。 -/
theorem d_a (x : (fine closed A).V → Λ) (hi : i ∈ A) (h : closed = true ∨ i ≠ 0) :
    (fine closed A).d0 Λ x (edgeA i hi h) =
      x (vertexW i closed (Or.inl hi)) - x (vertexV i closed hi) :=
  Cells.d0_apply _ _ _ _

/-- 可視な b_i での微分は v_{i+1} と w_i の値の差。 -/
theorem d_b (x : (fine closed A).V → Λ) (hi : i + 1 ∈ A) :
    (fine closed A).d0 Λ x (edgeB i closed hi) =
      x (vertexV (i + 1) closed hi) - x (vertexW i closed (Or.inr hi)) :=
  Cells.d0_apply _ _ _ _

end SHIGURE.LawSupport.Cycle
