import Formal.SHIGURE.Part5.Diagnostics.Cells
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# 構成16.12　向きを選んだ有限単純グラフ

## Implementation notes

辺の向きを残した有限セル系から無向グラフを取り出す。単純性により無向辺から元の出現を一意に回収できる。
-/

open SimpleGraph
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{u})

/-- 構成16.12 の一辺に対応する無向辺。 -/
def ends (e : K.E) : Sym2 K.V := s(K.s e, K.t e)

/-- 構成16.12 が定義16.1 のセルに課す面なし有限単純グラフの条件。 -/
structure Simple : Prop where
  /-- 構成16.12 では三重交差は空。 -/
  noFace : IsEmpty K.F
  /-- 構成16.12 の辺の両端は異なる。 -/
  distinct : ∀ e, K.s e ≠ K.t e
  /-- 構成16.12 の無向辺に重複がない。 -/
  unique : Function.Injective (ends K)

/-- 構成16.12 の無向グラフ。 -/
def graph : SimpleGraph K.V := fromEdgeSet (Set.range (ends K))

/-- 構成16.12 の辺の出現と隣接の対応。 -/
theorem adj_iff (h : Simple K) (x y : K.V) :
    (graph K).Adj x y ↔ ∃ e, ends K e = s(x,y) := by
  rw [graph,fromEdgeSet_adj]
  refine ⟨fun h' => h'.1,fun ⟨e,he⟩ => ⟨⟨e,he⟩,?_⟩⟩
  rw [ends,Sym2.eq_iff] at he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.distinct e
  · exact (h.distinct e).symm

/-- 構成16.12 の各辺の両端は隣接する。 -/
theorem adjacent (h : Simple K) (e : K.E) :
    (graph K).Adj (K.s e) (K.t e) :=
  (adj_iff K h _ _).mpr ⟨e,rfl⟩

end SHIGURE.Diagnostic.Operation
