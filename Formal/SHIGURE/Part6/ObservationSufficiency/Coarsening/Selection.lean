import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Fixed

/-!
# 定理20.9　元の入力での選択から自然切断を生成する

## Implementation notes

同型が何通りあっても固定元の行き先は一通りなので、同型を選ぶ代わりに
行き先を有限探索する。これで元の入力の選択を一度行えば、以降の同型入力では
行順を指定せずに自然な選択を計算できる。
-/

namespace SHIGURE.Coarsening.Table

open CategoryTheory
universe u

namespace Fixed

variable {M : Table.{u}} {R : M.Candidate} (hf : M.Fixed R)
  (N : Table.{u}) (hn : Nonempty (M.Iso N))

include hf hn in
/-- 定理20.9 の固定元を同型な入力へ運んで得られる候補は一意。 -/
theorem unique_image :
    ∃! Q : N.Candidate, Q ∈ Finset.univ ∧ ∃ a : M.Iso N, a.transport R = Q := by
  obtain ⟨a⟩ := hn
  refine ⟨a.transport R, ⟨Finset.mem_univ _, a, rfl⟩, ?_⟩
  rintro _ ⟨_, b, rfl⟩
  exact hf.transport_eq b a

/-- 定理20.9 の同型入力での値。候補表と同型表を有限走査して唯一の像を返す。 -/
def value : N.Candidate :=
  Finset.univ.choose (fun Q => ∃ a : M.Iso N, a.transport R = Q) (hf.unique_image N hn)

/-- 定理20.9 の生成値は任意の同型での輸送と一致する。 -/
theorem value_eq (a : M.Iso N) : hf.value N hn = a.transport R := by
  obtain ⟨b, hb⟩ := Finset.choose_property
    (fun Q => ∃ a : M.Iso N, a.transport R = Q) Finset.univ (hf.unique_image N hn)
  exact hb.symm.trans (hf.transport_eq b a)

/-- 定理20.9 の生成値の極大性。 -/
theorem value_maximal (hm : Maximal M.Safe R) : Maximal N.Safe (hf.value N hn) := by
  obtain ⟨a⟩ := hn
  rw [hf.value_eq N _ a]
  exact a.maximal_transport R hm

/-- 定理20.9 の生成値は同型な二つの入力の間の任意の同型に関して自然。 -/
theorem value_natural {P : Table.{u}} (hp : Nonempty (M.Iso P)) (b : N.Iso P) :
    b.transport (hf.value N hn) = hf.value P hp := by
  obtain ⟨a⟩ := hn
  rw [hf.value_eq N _ a, hf.value_eq P _ (a.trans b), Table.Iso.transport_trans]

/-- 定理20.9 の自然切断。固定元から全同型入力での値を計算する。 -/
def sectionOf (hm : Maximal M.Safe R) : ((component M).ι ⋙ maxima).sections :=
  ⟨fun X => ⟨hf.value X.obj X.property, hf.value_maximal X.obj X.property hm⟩,
    fun {X Y} f => Subtype.ext (hf.value_natural X.obj X.property Y.property f.hom)⟩

/-- 自然切断の元の入力での値は指定された固定元。 -/
theorem sectionOf_base (hm : Maximal M.Safe R) :
    ((hf.sectionOf hm).val ⟨M, ⟨𝟙 M⟩⟩).val = R :=
  (hf.value_eq M ⟨Table.Iso.refl M⟩ (Table.Iso.refl M)).trans (Table.Iso.transport_refl R)

end Fixed

variable (M : Table.{u}) (ts : List M.T) (vs : List M.V)
  (ht : ∀ t, t ∈ ts) (hv : ∀ v, v ∈ vs)

/-- 定理20.9 の有限計算。成功なら自然切断、失敗なら不存在の反証表を返す。 -/
def solve : ((component M).ι ⋙ maxima).sections ⊕ Finset (M.Candidate × M.Iso M) :=
  match h : M.select ts vs ht hv with
  | some _ => .inl ((M.select_some ts vs ht hv h).2.sectionOf (M.select_some ts vs ht hv h).1)
  | none => .inr M.refutations

/-- 定理20.9 の切断の生成は元の入力での選択を拡張する。 -/
theorem solve_section {s} (h : M.solve ts vs ht hv = .inl s) :
    M.select ts vs ht hv = some (s.val ⟨M, ⟨𝟙 M⟩⟩).val := by
  unfold solve at h
  split at h
  · next R he =>
      cases h
      rw [Fixed.sectionOf_base]
      exact he
  · cases h

/-- 定理20.9 の失敗結果はすべての極大安全元に、それを動かす自己同型を与える。 -/
theorem solve_refutations {s} (h : M.solve ts vs ht hv = .inr s) :
    (∀ R a, (R, a) ∈ s ↔ Maximal M.Safe R ∧ a.transport R ≠ R) ∧
    (∀ R, Maximal M.Safe R → ∃ a, (R, a) ∈ s) := by
  unfold solve at h
  split at h
  · cases h
  · next he =>
      cases h
      exact ⟨M.mem_refutations, M.select_refutations ts vs ht hv he⟩

/-- 定理20.9 の判定・生成の完全性。存在するとき、かつそのときに限り切断を返す。 -/
theorem solve_iff : (∃ s, M.solve ts vs ht hv = .inl s) ↔ M.Choosable := by
  constructor
  · exact fun ⟨s, _⟩ => ⟨s.val, s.property⟩
  · intro hc
    cases h : M.solve ts vs ht hv with
    | inl s => exact ⟨s, rfl⟩
    | inr s =>
      obtain ⟨R, hm, hf⟩ := M.choosable_iff.mp hc
      obtain ⟨hs, hr⟩ := M.solve_refutations ts vs ht hv h
      obtain ⟨a, ha⟩ := hr R hm
      exact ((hs R a).mp ha).2 (hf a) |>.elim

end SHIGURE.Coarsening.Table
