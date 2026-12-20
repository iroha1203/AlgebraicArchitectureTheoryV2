import Formal.SHIGURE.Part5.Diagnostics.LawDescent
import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization

/-!
# 定理20.13　十分な評価の降下と支持部分集合の指示関数

## Implementation notes

定義16.1 の `ReadingData` と、実現した値だけを含む `Label` を使う。
一つの有限値表を原始観測として宣言できるので、式の型は一点で足りる。
空の支持には値 1 のラベルが発生しないため、ラベルの構成と空支持の場合を分ける。
-/

namespace SHIGURE.LawSupport

open Diagnostic
universe s u v
variable {S L : Type s} {T : Type u} {W : L → Type v}

/-- 定理20.13 の十分性は定理20.4 の評価ごとの出力十分性と同じ条件。 -/
theorem sufficient_iff (q : S → T) (f : ∀ l, S → W l) :
    Sufficient f q ↔ ∀ l, Query.Sufficient q (f l) :=
  ⟨fun h l _ _ => h l _ _, fun h l _ _ he => h l he⟩

/-- 定理20.13 が許す評価族。任意の表を reading で引き戻して原始観測とする。 -/
def pulled.{e} (q : S → T) (f : ∀ l, T → W l) : ReadingData.{s,v,e} S L W where
  Expr _ := PUnit.{e + 1}
  expr _ := PUnit.unit
  eval l _ x := f l (q x)

/-- 任意の表の引戻しは粗い reading に関して十分。 -/
theorem pulled_sufficient.{e} (q : S → T) (f : ∀ l, T → W l) :
    Sufficient (pulled.{s,u,v,e} q f).value q :=
  fun l _ _ h => congrArg (f l) h

/-- 定理20.13 の各評価は、十分ならば一意の表の引戻し。 -/
theorem pulled_iff.{e} {q : S → T} (hq : Function.Surjective q)
    (D : ReadingData.{s,v,e} S L W) :
    Sufficient D.value q ↔ ∃! f, (pulled.{s,u,v,e} q f).value = D.value := by
  constructor
  · intro h
    refine ⟨descend D.value q hq, funext (descend_comp D.value q hq h), ?_⟩
    exact fun f hf => funext fun l => descend_unique D.value q hq l (congrFun hf l)
  · rintro ⟨f, hf, _⟩
    rw [← hf]
    exact pulled_sufficient q f

noncomputable section

open Classical

/-- 定理20.13 の指示関数を原始表とした評価族。添字は一つ、値は二値。 -/
def indicator.{w,e} (q : S → T) (A : Set T) :
    ReadingData.{s,w,e} S PUnit.{s + 1} (fun _ => ULift.{w} Bool) :=
  pulled q (fun _ t => ULift.up (decide (t ∈ A)))

/-- 指示関数の十分性は粗い reading での生成から従う。 -/
theorem indicator_sufficient.{w,e} (q : S → T) (A : Set T) :
    Sufficient (indicator.{s,u,w,e} q A).value q :=
  pulled_sufficient _ _

/-- 指示関数の値が 1 となる条件。 -/
theorem indicator_true.{w,e} (q : S → T) (A : Set T) (x : S) :
    (indicator.{s,u,w,e} q A).value PUnit.unit x = ULift.up true ↔ q x ∈ A := by
  change ULift.up.{w} (decide (q x ∈ A)) = ULift.up true ↔ _
  simp

/-- 空でない支持部分集合に対する定理20.13 の値 1 の実現ラベル。 -/
def trueLabel.{w,e} (q : S → T) (hq : Function.Surjective q)
    (A : Set T) (ha : A.Nonempty) : Label (indicator.{s,u,w,e} q A).value :=
  ⟨PUnit.unit, ULift.up true, by
    obtain ⟨t, ht⟩ := ha
    obtain ⟨x, rfl⟩ := hq t
    exact ⟨x, (indicator_true _ _ x).mpr ht⟩⟩

/-- 定理20.13 の指示関数の値 1 の成分は指定した支持部分集合全体に一致する。 -/
theorem trueLabel_set.{w,e} (q : S → T) (hq : Function.Surjective q)
    (A : Set T) (ha : A.Nonempty) :
    labelSet (indicator.{s,u,w,e} q A).value q hq (trueLabel q hq A ha) = A := by
  ext t
  obtain ⟨x, rfl⟩ := hq t
  rw [mem_labelSet, descend_apply _ _ _ (indicator_sufficient q A)]
  exact indicator_true _ _ _

/-- 空集合の指示関数では値 1 のラベルは生じない。 -/
theorem empty_no_true.{w,e} (q : S → T) (a : Label (indicator.{s,u,w,e} q ∅).value) :
    a.2.val ≠ ULift.up true := by
  obtain ⟨l, z, x, rfl⟩ := a
  cases l
  exact fun h => (indicator_true.{s,u,w,e} q ∅ x).mp h

end
end SHIGURE.LawSupport
