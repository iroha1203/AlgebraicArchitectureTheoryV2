import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Search
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Automorphisms
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Lex

/-!
# 定理20.9　固定元の検査、生成と不存在の反証

## Implementation notes

極大安全元と自己同型は原始入力からすべて列挙する。判定も反証も列挙順に依存しない。
固定元が複数あるときに元の入力で一つを出力する段階だけ、入力表の値・頂点の行順で
同値関係の二値表を辞書式に比較する。これにより、分割の包含順序を全順序とする
仮定や、極大安全元の間の優先度を外から与える仮定を使わずに済む。
-/

namespace SHIGURE.Coarsening

universe u

namespace Partition

variable {X : Type u}

/-- 定理20.9 の出力を一つに定めるための関係の二値表。 -/
def bits (xs : List X) (P : Partition X) : List (List Bool) :=
  xs.map fun x => xs.map fun y => decide (P.rel x y)

/-- 全行を含めば二値表から分割が決まる。重複する行があってもよい。 -/
theorem bits_injective {xs : List X} (h : ∀ x, x ∈ xs) : Function.Injective (bits xs) := by
  intro P Q he
  apply ext
  intro x y
  have e := List.map_inj_left.mp (List.map_inj_left.mp he x (h x)) y (h y)
  exact ⟨fun hxy => of_decide_eq_true (e.symm.trans (decide_eq_true hxy)),
    fun hxy => of_decide_eq_true (e.trans (decide_eq_true hxy))⟩

end Partition

namespace Table

variable (M : Table.{u})

/-- 定理20.9 の全自己同型に固定される極大安全元の表。 -/
def fixedCandidates : Finset M.Candidate := M.maximalCandidates.filter M.Fixed

/-- 定理20.9 の固定元の全列挙の健全性と完全性。 -/
theorem mem_fixedCandidates (R : M.Candidate) :
    R ∈ M.fixedCandidates ↔ Maximal M.Safe R ∧ M.Fixed R := by
  rw [fixedCandidates, Finset.mem_filter, M.mem_maximalCandidates]

/-- 定理20.9 で自然な選択が可能な入力を原始表から判定できる。 -/
theorem fixedCandidates_nonempty : M.fixedCandidates.Nonempty ↔ M.Choosable := by
  rw [M.choosable_iff]
  exact exists_congr M.mem_fixedCandidates

/-- 定理20.9 の有限判定。 -/
def canChoose : Bool := decide M.fixedCandidates.Nonempty

/-- 定理20.9 の有限判定の健全性と完全性。 -/
theorem canChoose_iff : M.canChoose = true ↔ M.Choosable :=
  decide_eq_true_iff.trans M.fixedCandidates_nonempty

/-- 定理20.9 の不存在の反証に使う、各極大安全元とそれを動かす自己同型の対の表。 -/
def refutations : Finset (M.Candidate × M.Iso M) :=
  M.maximalCandidates.biUnion fun R => (M.movers R).image (Prod.mk R)

/-- 反証表に含まれる対を原始入力の輸送で特徴づける。 -/
theorem mem_refutations (R : M.Candidate) (a : M.Iso M) :
    (R, a) ∈ M.refutations ↔ Maximal M.Safe R ∧ a.transport R ≠ R := by
  simp only [refutations, Finset.mem_biUnion, mem_maximalCandidates, Finset.mem_image,
    mem_movers, Prod.mk.injEq]
  constructor
  · rintro ⟨Q, hm, b, hb, rfl, rfl⟩
    exact ⟨hm, hb⟩
  · exact fun ⟨hm, ha⟩ => ⟨R, hm, a, ha, rfl, rfl⟩

/-- 定理20.9 の不存在の検証。表がすべての極大安全元を覆うとき、かつそのときに限る。 -/
theorem refutations_cover :
    (∀ R, Maximal M.Safe R → ∃ a, (R, a) ∈ M.refutations) ↔ ¬ M.Choosable := by
  rw [M.choosable_iff]
  constructor
  · rintro h ⟨R, hm, hf⟩
    obtain ⟨a, ha⟩ := h R hm
    exact ((M.mem_refutations R a).mp ha).2 (hf a)
  · intro h R hm
    obtain ⟨a, ha⟩ := (M.movers_nonempty R).mpr (fun hf => h ⟨R, hm, hf⟩)
    exact ⟨a, (M.mem_refutations R a).mpr ⟨hm, (M.mem_movers R a).mp ha⟩⟩

variable (ts : List M.T) (vs : List M.V) (ht : ∀ t, t ∈ ts) (hv : ∀ v, v ∈ vs)

/-- 入力の値と頂点の行を使う辞書式比較のための二つの表。 -/
def code (R : M.Candidate) : List (List (List Bool)) :=
  [Partition.bits ts R.1, Partition.bits vs R.2]

include ht hv in
/-- 原始表の行を使えば異なる候補を区別できる。 -/
theorem code_injective : Function.Injective (M.code ts vs) := by
  intro R Q he
  obtain ⟨h₁, h₂⟩ := List.cons.inj he
  exact Prod.ext (Partition.bits_injective ht h₁)
    (Partition.bits_injective hv (List.cons.inj h₂).1)

/-- 定理20.9 の元の入力での選択。行順を使うのは複数の固定元から選ぶときだけ。 -/
def select : Option M.Candidate :=
  if h : M.fixedCandidates.Nonempty then
    some (@Finset.min' _ (LinearOrder.lift' _ (M.code_injective ts vs ht hv))
      M.fixedCandidates h)
  else none

/-- 定理20.9 の選択で値が返れば、その値は全自己同型で固定された極大安全元。 -/
theorem select_some {R : M.Candidate} (h : M.select ts vs ht hv = some R) :
    Maximal M.Safe R ∧ M.Fixed R := by
  unfold select at h
  split at h
  · cases h
    exact (M.mem_fixedCandidates _).mp
      (@Finset.min'_mem _ (LinearOrder.lift' _ (M.code_injective ts vs ht hv))
        M.fixedCandidates (by assumption))
  · cases h

/-- 定理20.9 の選択が値を返さないことと自然な選択の不存在は同値。 -/
theorem select_none_iff : M.select ts vs ht hv = none ↔ ¬ M.Choosable := by
  rw [← M.fixedCandidates_nonempty, select]
  split <;> simp_all

/-- 定理20.9 の有限計算が値を返さないとき、全極大安全元に対して反証を生成する。 -/
theorem select_refutations (h : M.select ts vs ht hv = none) :
    ∀ R, Maximal M.Safe R → ∃ a, (R, a) ∈ M.refutations :=
  M.refutations_cover.mpr ((M.select_none_iff ts vs ht hv).mp h)

end Table
end SHIGURE.Coarsening
