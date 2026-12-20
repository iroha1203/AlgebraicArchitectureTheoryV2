import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Comparison
import Mathlib.Data.Set.Card

/-!
# 定理20.14　有限 Law 族の幅

## Implementation notes

幅は定義16.1 の実現ラベルだけを数える。これで空の Source では指定式が
存在していても幅は零になる。非空の Source については幅零と式の不在が一致する。
-/

namespace SHIGURE.LawSupport

open Diagnostic
universe s u t j
noncomputable section

variable {S L : Type s} {U : Type u} {W : L → Type t} (q : S → U)
  (hq : Function.Surjective q) (D : ReadingData.{s,t,j} S L W)

/-- 定理20.14 の幅 k 以下の Law 族。どの実現ラベルの値集合も k 元以下。 -/
def Width (k : ℕ) : Prop := ∀ a, (labelSet D.value q hq a).ncard ≤ k

include hq in
/-- 定理20.14 で十分な評価の幅が零となる条件は、発生ラベルが存在しないこと。 -/
theorem width_zero_iff [Finite S] (h : Sufficient D.value q) :
    Width q hq D 0 ↔ IsEmpty (Label D.value) := by
  letI := finite_target q hq
  constructor
  · intro hw
    refine ⟨fun a => ?_⟩
    have he := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero (hw a))
    exact (labelSet_nonempty D.value q hq h a).ne_empty he
  · exact fun he a => (he.false a).elim

/-- 非空な Source では少なくとも一式があれば幅零にはならない。 -/
theorem width_zero_iff_empty [Finite S] [Nonempty S] (h : Sufficient D.value q) :
    Width q hq D 0 ↔ IsEmpty L := by
  rw [width_zero_iff q hq D h]
  obtain ⟨x⟩ := ‹Nonempty S›
  exact ⟨fun he => ⟨fun l => he.false ⟨l, Set.rangeFactorization (D.value l) x⟩⟩,
    fun he => ⟨fun a => he.false a.1⟩⟩

/-- 有限 Source からの観測なら、全支持の大きさは任意の Law 族の幅の上界。 -/
theorem width_all [Finite S] : Width q hq D (Nat.card U) := by
  letI := finite_target q hq
  exact fun _ => Set.ncard_le_card _

/-- 定理20.14 の幅 k 以下の観測では、k よりも大きい全支持はどの成分にも現れない。 -/
theorem Width.proper {q : S → U} {hq : Function.Surjective q} {D : ReadingData.{s,t,j} S L W}
    {k : ℕ} (h : Width q hq D k) (hk : k < Nat.card U) (a : Label D.value) :
    labelSet D.value q hq a ≠ Set.univ := by
  intro e
  have ha := h a
  rw [e, Set.ncard_univ] at ha
  exact hk.not_ge ha

end
end SHIGURE.LawSupport
