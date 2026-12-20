import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Encoding

/-!
# 定理20.9　行順や番号付けを受け取らない自然切断の生成

## Implementation notes

入力が順序を持たない有限表の場合にも、固定元の全列挙と最小の符号の単射性で
一元を取り出せる。番号付けの全列挙には時間が掛かるが、計算結果に切断そのものと
元の入力での具体的な値を含められる。行順が既知の場合はより軽い `solve` も使える。
-/

namespace SHIGURE.Coarsening.Table

open CategoryTheory
universe u

variable (M : Table.{u})

/-- 定理20.9 の抽象的な有限表からの選択。最小符号に関する全順序は固定元の上だけに置く。 -/
def winner (h : M.fixedCandidates.Nonempty) : M.fixedCandidates :=
  @Finset.min' _ (LinearOrder.lift' _ M.leastCode_injective) M.fixedCandidates.attach h.attach

/-- 選択した固定元の符号はどの固定元の符号以下でもある。 -/
theorem winner_le (h : M.fixedCandidates.Nonempty) (R : M.fixedCandidates) :
    M.leastCode (M.winner h).val ≤ M.leastCode R.val :=
  @Finset.min'_le _ (LinearOrder.lift' _ M.leastCode_injective) M.fixedCandidates.attach R
    (Finset.mem_attach _ _)

/-- 定理20.9 の有限表だけによる生成。成功なら元の入力での値と切断、失敗なら反証表を返す。 -/
def solveCanonical :
    (M.Candidate × ((component M).ι ⋙ maxima).sections) ⊕ Finset (M.Candidate × M.Iso M) :=
  if h : M.fixedCandidates.Nonempty then
    let R := M.winner h
    let hp := (M.mem_fixedCandidates R.val).mp R.property
    .inl (R.val, hp.2.sectionOf hp.1)
  else .inr M.refutations

/-- 定理20.9 の成功結果。返した値は固定された極大安全元であり、切断の元の入力での値。 -/
theorem solveCanonical_success {R s} (h : M.solveCanonical = .inl (R, s)) :
    Maximal M.Safe R ∧ M.Fixed R ∧ (s.val ⟨M, ⟨𝟙 M⟩⟩).val = R := by
  unfold solveCanonical at h
  split at h
  · next hn =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
      obtain ⟨hm, hf⟩ := (M.mem_fixedCandidates _).mp (M.winner hn).property
      exact ⟨hm, hf, hf.sectionOf_base hm⟩
  · cases h

/-- 定理20.9 の失敗結果。反証表の全対が正しく、かつ全極大安全元が反証される。 -/
theorem solveCanonical_failure {s} (h : M.solveCanonical = .inr s) :
    (∀ R a, (R, a) ∈ s ↔ Maximal M.Safe R ∧ a.transport R ≠ R) ∧
    (∀ R, Maximal M.Safe R → ∃ a, (R, a) ∈ s) := by
  unfold solveCanonical at h
  split at h
  · cases h
  · next hn =>
      cases h
      exact ⟨M.mem_refutations, M.refutations_cover.mpr
        (fun hc => hn (M.fixedCandidates_nonempty.mpr hc))⟩

/-- 定理20.9 の有限計算の健全性と完全性。行順も自己同型表も入力に要しない。 -/
theorem solveCanonical_iff :
    (∃ R s, M.solveCanonical = .inl (R, s)) ↔ M.Choosable := by
  rw [← M.fixedCandidates_nonempty]
  unfold solveCanonical
  split
  · next h => exact ⟨fun _ => h, fun _ => ⟨_, _, rfl⟩⟩
  · next h =>
      constructor
      · rintro ⟨_, _, he⟩
        cases he
      · exact fun he => (h he).elim

end SHIGURE.Coarsening.Table
