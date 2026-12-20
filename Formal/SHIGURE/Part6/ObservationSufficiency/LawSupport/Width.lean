import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Comparison
import Mathlib.Data.Set.Card

/-!
# 定理20.14　有限 Law 族の幅

## Implementation notes

定義16.1 の各実現ラベルの値集合を測る。定理20.14 の有限 Source と全射から
標的も有限となり、自然数の濃度で幅を計算できる。一般の型でも無限集合を
幅零に含めないように、定義には `Set.encard` を用いる。
空の Source では指定式が存在していても実現ラベルがなく幅は零になる。
非空の Source では、十分な評価の幅零と式の不在が一致する。
-/

namespace SHIGURE.LawSupport

open Diagnostic
universe s u t j
noncomputable section

variable {S L : Type s} {U : Type u} {W : L → Type t} (q : S → U)
  (hq : Function.Surjective q) (D : ReadingData.{s,t,j} S L W)

/-- 定理20.14 の幅 k 以下の Law 族。全射への十分な評価について、
どの実現ラベルの値集合も有限で k 元以下であることを表す。 -/
def Width (k : ℕ) : Prop := ∀ a, (labelSet D.value q hq a).encard ≤ k

/-- 定理20.14 の有限 Source では全射の標的も有限で、通常の濃度で幅を測れる。 -/
theorem width_iff_ncard [Finite S] (k : ℕ) :
    Width q hq D k ↔ ∀ a, (labelSet D.value q hq a).ncard ≤ k := by
  letI := finite_target q hq
  exact forall_congr' fun _ =>
    Set.encard_le_coe_iff_finite_ncard_le.trans (and_iff_right (Set.toFinite _))

include hq in
/-- 定理20.14 で十分な評価の幅が零となる条件は、発生ラベルが存在しないこと。 -/
theorem width_zero_iff (h : Sufficient D.value q) :
    Width q hq D 0 ↔ IsEmpty (Label D.value) := by
  constructor
  · intro hw
    refine ⟨fun a => ?_⟩
    exact (labelSet_nonempty D.value q hq h a).encard_pos.not_ge (hw a)
  · exact fun he a => (he.false a).elim

/-- 非空な Source では十分な評価が幅零になるのは式がないときに限る。 -/
theorem width_zero_iff_empty [Nonempty S] (h : Sufficient D.value q) :
    Width q hq D 0 ↔ IsEmpty L := by
  rw [width_zero_iff q hq D h]
  obtain ⟨x⟩ := ‹Nonempty S›
  exact ⟨fun he => ⟨fun l => he.false ⟨l, Set.rangeFactorization (D.value l) x⟩⟩,
    fun he => ⟨fun a => he.false a.1⟩⟩

/-- 有限 Source からの観測なら、全支持の大きさは任意の Law 族の幅の上界。 -/
theorem width_all [Finite S] : Width q hq D (Nat.card U) := by
  letI := finite_target q hq
  exact (width_iff_ncard q hq D _).mpr fun _ => Set.ncard_le_card _

/-- 定理20.14 の幅 k 以下の観測では、k よりも大きい全支持はどの成分にも現れない。 -/
theorem Width.proper {q : S → U} {hq : Function.Surjective q} {D : ReadingData.{s,t,j} S L W}
    {k : ℕ} (h : Width q hq D k) (hk : k < Nat.card U) (a : Label D.value) :
    labelSet D.value q hq a ≠ Set.univ := by
  intro e
  have ha := (Set.encard_le_coe_iff_finite_ncard_le.mp (h a)).2
  rw [e, Set.ncard_univ] at ha
  exact hk.not_ge ha

end
end SHIGURE.LawSupport
