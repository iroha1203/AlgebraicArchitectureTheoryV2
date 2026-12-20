import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Vertices

/-!
# 例20.15　第二領域の連結性

## Implementation notes

B には全ての w_i が属する。各 i+1 が零でないとき、二辺 b_i と a_{i+1}
を通じて閉元の値を隣へ移せる。巡回群の最小非負代表を使うと、
零へ戻る一歩を使わずに全ての点へ到達できる。
-/

namespace SHIGURE.LawSupport.Cycle

universe r
variable {k : ℕ} {Λ : Type r} [Field Λ]

/-- 例20.15 で全ての w_i は B から可視。 -/
theorem right_visible (i : C k) : i ∈ rightSet k ∨ i + 1 ∈ rightSet k := by
  by_cases h : i = 0
  · subst i
    exact Or.inr (next_ne 0)
  · exact Or.inl h

/-- 例20.15 の B の頂点 w_i。 -/
def rightW (i : C k) : (fine true (rightSet k)).V := vertexW i true (right_visible i)

variable (x : (fine true (rightSet k)).V → Λ) (h : (fine true (rightSet k)).d0 Λ x = 0)

include h in
/-- 例20.15 の B の閉元は a_i の両端で一致。 -/
theorem right_a (i : C k) (hi : i ∈ rightSet k) :
    x (rightW i) = x (vertexV i true hi) := by
  have he := congrFun h (edgeA i hi (Or.inl rfl))
  rw [d_a, Pi.zero_apply, sub_eq_zero] at he
  exact he

include h in
/-- 第二領域には 0 へ戻る二辺を除き、隣り合う w を結ぶ二辺がある。 -/
theorem right_next (i : C k) (hi : i + 1 ≠ 0) :
    x (rightW (i + 1)) = x (rightW i) := by
  have he := congrFun h (edgeB i true (A := rightSet k) hi)
  rw [d_b, Pi.zero_apply, sub_eq_zero] at he
  exact (right_a x h (i + 1) hi).trans he

include h in
/-- 第二領域の閉元は全ての w で同じ値。 -/
theorem right_w_constant (i : C k) : x (rightW i) = x (rightW 0) := by
  have aux (n : ℕ) (hn : n < size k) : x (rightW (n : C k)) = x (rightW 0) := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      have hne : (n : C k) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        intro he
        have hv := ZMod.val_natCast_of_lt hn
        rw [he, ZMod.val_zero] at hv
        exact Nat.succ_ne_zero _ hv.symm
      rw [Nat.cast_succ, right_next x h _ hne]
      exact ih (Nat.lt_of_succ_lt hn)
  simpa only [ZMod.natCast_zmod_val] using aux i.val (ZMod.val_lt i)

include h in
/-- 例20.15 の B 上で零次の閉元は定数関数。 -/
theorem right_connected (p : (fine true (rightSet k)).V) : x p = x (rightW 0) := by
  rcases vertex_cases p with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (right_a x h i hi).symm.trans (right_w_constant x h i)
  · exact right_w_constant x h i

end SHIGURE.LawSupport.Cycle
