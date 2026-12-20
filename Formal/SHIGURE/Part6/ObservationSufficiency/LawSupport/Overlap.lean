import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Regional

/-!
# 例20.15　実セル交差は二点

## Implementation notes

定理16.24 の交差の可視性を二つの支持条件へ分ける。各辺と v_i では
同じ添字が A、B の両方に必要となる。w_i だけは異なる添字で条件を満たせる。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic Diagnostic.Gluing

/-- 例20.15 の唯一のラベルでの実セル交差は両側での可視性を要求する。 -/
theorem seen_both {T : Type*} (S A B : Set T) :
    (∃ t, t ∈ (S ∩ A) ×ˢ (S ∩ B) ∧ t ∈ (Set.univ : Set T) ×ˢ Set.univ) ↔
      (∃ t, t ∈ S ∧ t ∈ A) ∧ ∃ t, t ∈ S ∧ t ∈ B := by
  rw [Area.meet_iff]
  simp only [Area.Seen, Set.mem_inter_iff, Set.mem_univ, and_true]

variable (k : ℕ)

/-- 例20.15 の実セル交差で頂点が見える条件。 -/
theorem meet_vertex (p : C k × Bool) :
    (∃ t, t ∈ (fineMeet k).support.v p ∧ t ∈ (fineMeet k).values ()) ↔
      p = w (-1) ∨ p = w 0 := by
  apply (seen_both (tags p) (leftFiber k) (rightFiber k)).trans
  obtain ⟨i, t⟩ := p
  cases t
  · erw [visible_v (leftSet k) i, visible_v (rightSet k) i]
    simp [leftSet, rightSet, w]
  · erw [visible_w (leftSet k) i, visible_w (rightSet k) i]
    constructor
    · rintro ⟨hi | hi, _⟩
      · exact Or.inr (congrArg w hi)
      · exact Or.inl (congrArg w (eq_neg_of_add_eq_zero_left hi))
    · rintro (hi | hi)
      · have e : i = -1 := congrArg Prod.fst hi
        subst i
        exact ⟨Or.inr (neg_add_cancel _), Or.inl (pred_ne k)⟩
      · have e : i = 0 := congrArg Prod.fst hi
        subst i
        exact ⟨Or.inl rfl, Or.inr (next_ne 0)⟩

/-- 例20.15 の実セル交差では細辺が一つも見えない。 -/
theorem meet_no_edges : IsEmpty ((fineMeet k).cells ()).E := by
  constructor
  rintro ⟨e, he⟩
  have h := (seen_both ((fineSupport k true).e e) (leftFiber k) (rightFiber k)).mp he
  rcases edge_cases e with ⟨i, h', rfl⟩ | ⟨i, rfl⟩
  · rw [visible_a (leftSet k) i h', visible_a (rightSet k) i h'] at h
    exact h.2 h.1
  · rw [visible_b (leftSet k) i true, visible_b (rightSet k) i true] at h
    exact h.2 h.1

/-- 例20.15 の実セル交差の第一頂点 w₋₁。 -/
def firstVertex : ((fineMeet k).cells ()).V :=
  ⟨w (-1), (meet_vertex k _).mpr (Or.inl rfl)⟩

/-- 例20.15 の実セル交差の第二頂点 w₀。 -/
def secondVertex : ((fineMeet k).cells ()).V :=
  ⟨w 0, (meet_vertex k _).mpr (Or.inr rfl)⟩

/-- 例20.15 の実セル交差は n = 2 の場合にも相異なる二頂点を持つ。 -/
theorem first_ne_second : firstVertex k ≠ secondVertex k :=
  fun h => pred_ne k (congrArg (fun p => p.val.1) h)

/-- 例20.15 の実セル交差に他の頂点はない。 -/
theorem meet_vertices (p : ((fineMeet k).cells ()).V) :
    p = firstVertex k ∨ p = secondVertex k :=
  ((meet_vertex k _).mp p.property).imp Subtype.ext Subtype.ext

/-- 例20.15 の粗い側の実セル交差には一点が残る。 -/
def meetPoint : ((coarseMeet k).cells ()).V :=
  ⟨(), (seen_both Set.univ (leftSet k) (rightSet k)).mpr
    ⟨⟨0, Set.mem_univ _, rfl⟩, -1, Set.mem_univ _, pred_ne k⟩⟩

/-- 例20.15 の粗い側の実セル交差は一点。 -/
theorem meet_unique (p : ((coarseMeet k).cells ()).V) : p = meetPoint k :=
  Subtype.ext (@Subsingleton.elim Unit _ _ _)

end SHIGURE.LawSupport.Cycle
