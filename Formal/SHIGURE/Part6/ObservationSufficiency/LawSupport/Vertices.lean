import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Edges

/-!
# 定理20.14 と例20.15　第一領域の三頂点

## Implementation notes

A と B を互いに補集合として定義する。A の w₋₁ と v₀ は両方の
グラフで b₋₁ により結ばれる。w₀ と v₀ が結ばれるのは閉路側だけである。
-/

namespace SHIGURE.LawSupport.Cycle

universe r
variable (k : ℕ)

/-- 例20.15 の第一領域 A。 -/
def leftSet : Set (C k) := {0}

/-- 例20.15 の第二領域 B。 -/
def rightSet : Set (C k) := (leftSet k)ᶜ

/-- 例20.15 の領域は交わらない。 -/
theorem disjoint : leftSet k ∩ rightSet k = ∅ :=
  Set.inter_compl_self _

/-- 例20.15 の二領域は全体を覆う。 -/
theorem covers : leftSet k ∪ rightSet k = Set.univ :=
  Set.union_compl_self _

/-- 例20.15 の第一領域は第二領域の点 −1 を含まない。 -/
theorem left_proper : leftSet k ≠ Set.univ := by
  intro h
  exact pred_ne k (show (-1 : C k) ∈ leftSet k from h.symm ▸ Set.mem_univ _)

/-- 例20.15 の第二領域は 0 を含まない。 -/
theorem right_proper : rightSet k ≠ Set.univ := by
  intro h
  have h' : (0 : C k) ∈ rightSet k := by rw [h]; exact Set.mem_univ _
  exact h' rfl

variable (closed : Bool)

/-- A の中心 v₀。 -/
def center : (fine closed (leftSet k)).V := vertexV 0 closed rfl

/-- A の端点 w₋₁。 -/
def previous : (fine closed (leftSet k)).V :=
  vertexW (-1) closed (Or.inr (show (-1 : C k) + 1 = 0 from neg_add_cancel _))

/-- A のもう一つの端点 w₀。 -/
def current : (fine closed (leftSet k)).V := vertexW 0 closed (Or.inl rfl)

/-- A の可視頂点の全て。 -/
theorem left_vertices (p : (fine closed (leftSet k)).V) :
    p = center k closed ∨ p = previous k closed ∨ p = current k closed := by
  rcases vertex_cases p with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · change i = 0 at hi
    subst i
    exact Or.inl rfl
  rcases hi with hi | hi
  · change i = 0 at hi
    subst i
    exact Or.inr (Or.inr rfl)
  · have hi' : i = -1 := eq_neg_of_add_eq_zero_left hi
    subst i
    exact Or.inr (Or.inl rfl)

variable {k closed} {Λ : Type r} [Field Λ]

/-- 閉路側・道側とも、零次の閉元は v₀ と w₋₁ で一致する。 -/
theorem center_previous (x : (fine closed (leftSet k)).V → Λ)
    (h : (fine closed (leftSet k)).d0 Λ x = 0) :
    x (center k closed) = x (previous k closed) := by
  have hi : (-1 : C k) + 1 ∈ leftSet k := neg_add_cancel _
  have he := congrFun h (edgeB (-1) closed hi)
  rw [d_b, Pi.zero_apply, sub_eq_zero] at he
  have hv : vertexV ((-1 : C k) + 1) closed hi = center k closed :=
    Subtype.ext (congrArg v (neg_add_cancel _))
  rw [hv] at he
  exact he

/-- 閉路側の A の零次の閉元は定数関数。 -/
theorem left_connected (x : (fine true (leftSet k)).V → Λ)
    (h : (fine true (leftSet k)).d0 Λ x = 0) (p : (fine true (leftSet k)).V) :
    x p = x (center k true) := by
  rcases left_vertices k true p with rfl | rfl | rfl
  · rfl
  · exact (center_previous x h).symm
  · have he := congrFun h (edgeA (0 : C k) (A := leftSet k) rfl (Or.inl rfl))
    rw [d_a, Pi.zero_apply, sub_eq_zero] at he
    exact he

end SHIGURE.LawSupport.Cycle
