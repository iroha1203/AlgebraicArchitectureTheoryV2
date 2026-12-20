import Formal.SHIGURE.Part5.Geometry.JumpBlocks

/-!
# 例16.11　二つの値ブロックと実セル交差

## Implementation notes

命題16.10 の合流前の各領域を、例16.11 の実現値の逆像として指定する。
Source の共通部分を使うと、異なる辺の端点が共有される場合を失う。
そこで定理16.24 の実セル交差を使い、同じ頂点の支持に属する二つの Source を選ぶ。
値域には例16.11 の幾何点で使う原始定数の零だけを要求する。
-/

open SHIGURE.Diagnostic.Gluing
noncomputable section
universe v
namespace SHIGURE.Diagnostic.Jump

variable {W : Type v} [Zero W] (t : W)

/-- 例16.11 の増加例で命題16.10 の合流を扱う領域系。各辺に一つの Source を置く。 -/
abbrev riseArea := (diagram (rising t)).confluenceArea

/-- 例16.11 の増加例で、原始定数または台帳の係数を実現する Source の集合。 -/
abbrev riseRegion (c : Bool) := (diagram (rising t)).valueRegion () (riseLabel t c).2

/-- 例16.11 の減少例で命題16.10 の合流を扱う領域系。各辺に二つの Source を置く。 -/
abbrev fallArea := (diagram (falling t)).confluenceArea

/-- 例16.11 の減少例で、原始定数または台帳の係数を実現する Source の集合。 -/
abbrev fallRegion (c : Bool) := (diagram (falling t)).valueRegion () (fallLabel t c).2

/-- 例16.11 の増加例の非零点で、辺 2 によって二つの領域を区別する。 -/
private theorem riseRegion_eq (ht : t ≠ 0) (c : Bool) :
    riseRegion t c = {s | if c then s.1 = 2 else s.1 ≠ 2} := by
  cases c
  · exact rise_valueRegion_false t ht
  · exact rise_valueRegion_true t ht

/-- 例16.11 の増加例の非零点で、定義16.1 の可視辺は二辺の道と一辺に分かれる。 -/
theorem rise_part_edge_iff (ht : t ≠ 0) (c : Bool) (j : Fin 3) :
    (∃ s ∈ ((riseArea t).part (riseRegion t c)).support.e j,
      s ∈ ((riseArea t).part (riseRegion t c)).values ()) ↔
      if c then j = 2 else j ≠ 2 := by
  rw [riseRegion_eq t ht c]
  constructor
  · rintro ⟨s, ⟨hs, hc⟩, _⟩
    rw [← (mem_edge s j).mp hs]
    exact hc
  · exact fun h => ⟨(j, ()), ⟨rfl, h⟩, Set.mem_univ _⟩

/-- 例16.11 の増加例の非零点で、各領域には少なくとも一つ欠ける辺がある。 -/
theorem not_full_rise_part (ht : t ≠ 0) (c : Bool) :
    ¬ Full ((riseArea t).part (riseRegion t c)) () := by
  intro h
  cases c
  · exact (rise_part_edge_iff t ht false 2).mp (h 2) rfl
  · exact (by decide : (0 : Fin 3) ≠ 2) ((rise_part_edge_iff t ht true 0).mp (h 0))

/-- 例16.11 の増加例の非零点で、二つの値の領域の和集合上に三角形全体が見える。 -/
theorem full_rise_union (ht : t ≠ 0) :
    Full ((riseArea t).part (riseRegion t false ∪ riseRegion t true)) () := by
  intro j
  apply (Area.union_iff ((riseArea t).support.e j) _ _ ((riseArea t).values ())).mpr
  by_cases h : j = 2
  · exact Or.inr ((rise_part_edge_iff t ht true j).mpr h)
  · exact Or.inl ((rise_part_edge_iff t ht false j).mpr h)

/-- 例16.11 の増加例の非零点で、道と残る一辺には共通の可視辺がない。 -/
theorem isEmpty_rise_meet_edge (ht : t ≠ 0) :
    IsEmpty (((riseArea t).meet (riseRegion t false) (riseRegion t true)).cells ()).E := by
  refine ⟨fun e => ?_⟩
  obtain ⟨ha, hb⟩ := (Area.meet_iff ((riseArea t).support.e e.val)
    (riseRegion t false) (riseRegion t true) ((riseArea t).values ())).mp e.property
  exact (rise_part_edge_iff t ht false e.val).mp ha ((rise_part_edge_iff t ht true e.val).mp hb)

/-- 例16.11 の増加例の非零点で、実セル交差に見える頂点は道の両端に一致する。 -/
theorem rise_meet_vertex_iff (ht : t ≠ 0) (j : Fin 3) :
    (∃ s ∈ ((riseArea t).meet (riseRegion t false) (riseRegion t true)).support.v j,
      s ∈ ((riseArea t).meet (riseRegion t false) (riseRegion t true)).values ()) ↔
      j = 0 ∨ j = 2 := by
  rw [riseRegion_eq t ht false, riseRegion_eq t ht true]
  constructor
  · rintro ⟨⟨_, s⟩, ⟨_, hs, h₂⟩, _⟩
    change s.1 = 2 at h₂
    change s ∈ (support Unit).v j at hs
    rw [mem_vertex, h₂] at hs
    exact hs.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
  · rintro (rfl | rfl)
    · exact ⟨((0, ()), (2, ())),
        ⟨⟨Or.inl rfl, by decide⟩, Or.inr rfl, rfl⟩, Set.mem_univ _, Set.mem_univ _⟩
    · exact ⟨((1, ()), (2, ())),
        ⟨⟨Or.inr rfl, by decide⟩, Or.inl rfl, rfl⟩, Set.mem_univ _, Set.mem_univ _⟩

/-- 例16.11 の増加例の非零点で、交差の零次コチェインの二座標を道の両端で指定する。 -/
def riseMeetEquiv (ht : t ≠ 0) :
    Bool ≃ (((riseArea t).meet (riseRegion t false) (riseRegion t true)).cells ()).V where
  toFun c := ⟨(if c then 2 else 0 : Fin 3),
    (rise_meet_vertex_iff t ht _).mpr (by cases c <;> simp)⟩
  invFun v := decide ((2 : Fin 3) = v.val)
  left_inv c := by cases c <;> rfl
  right_inv v := by
    apply Subtype.ext
    change (if decide ((2 : Fin 3) = v.val) then 2 else 0 : Fin 3) = v.val
    rcases (rise_meet_vertex_iff t ht v.val).mp v.property with h | h <;> rw [h] <;> rfl

/-- 例16.11 の増加例の非零点で `riseMeetEquiv` の座標順を頂点番号で読む。 -/
theorem riseMeetEquiv_apply (ht : t ≠ 0) (c : Bool) :
    (riseMeetEquiv t ht c).val = if c then (2 : Fin 3) else 0 := rfl

/-- 例16.11 の減少例で、各辺に置いた二種類の Source がそれぞれ全辺を実現する。 -/
theorem full_fall_part (c : Bool) :
    Full ((fallArea t).part (fallRegion t c)) () := by
  intro j
  apply ((diagram (falling t)).seen_valueRegion_iff () (fallLabel t c).2
    ((support Bool).e j)).mpr
  exact ⟨(j, c), rfl, rfl⟩

/-- 例16.11 の減少例で、合流後の三角形には各辺の原始定数が見える。 -/
theorem full_fall_union :
    Full ((fallArea t).part (fallRegion t false ∪ fallRegion t true)) () := by
  intro j
  exact (Area.union_iff ((fallArea t).support.e j) _ _ ((fallArea t).values ())).mpr
    (Or.inl (full_fall_part t false j))

/-- 例16.11 の減少例で各辺に二種類の Source があるため、交差でも一周できる。 -/
theorem full_fall_meet :
    Full ((fallArea t).meet (fallRegion t false) (fallRegion t true)) () := by
  intro j
  exact (Area.meet_iff ((fallArea t).support.e j) _ _ ((fallArea t).values ())).mpr
    ⟨full_fall_part t false j, full_fall_part t true j⟩

end SHIGURE.Diagnostic.Jump
