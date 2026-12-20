import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Comparison
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Empty

/-!
# 定理20.13　全十分 Law 族と支持安全性

## Implementation notes

逆方向は与えられた支持の指示関数を式として宣言し、一次比較の直和から
実現ラベルの成分を取り出す。空集合のときには比較の両側で H¹ が零になる。
任意の有限族と、各式の値の型も有限とした場合の両方で同じ条件が得られる。
-/

namespace SHIGURE.LawSupport.Primitive

open CategoryTheory Diagnostic HomologicalComplex
universe s u v w r
noncomputable section

variable {S : Type s} {T : Type v} {U : Type w} {K M : Cells.{u}}
  (P : Primitive S T U K M) (k : Type r) [Field k]

/-- 定理20.13 の逆方向には、各支持の指示関数一つからなる族の比較だけで十分。 -/
theorem safe_of_indicators.{t,j}
    (h : ∀ A : Set U, IsIso (homologyMap
      (P.lawMap k (indicator.{s,w,t,j} P.coarse A) (indicator_sufficient P.coarse A)) 1)) :
    P.Safe k := by
  intro A
  rcases Set.eq_empty_or_nonempty A with rfl | ha
  · exact P.one_empty k
  · let D := indicator.{s,w,t,j} P.coarse A
    let a : Label D.value := trueLabel P.coarse P.coarse_surj A ha
    have he : P.region D a = A := trueLabel_set P.coarse P.coarse_surj A ha
    have hb : Function.Bijective (P.lawOne k D (indicator_sufficient P.coarse A)) :=
      (ConcreteCategory.isIso_iff_bijective _).mp (h A)
    have hc := (P.lawOne_iff k D (indicator_sufficient P.coarse A)).mp hb a
    rwa [he] at hc

/-- 定理20.13。支持安全性は全十分有限 Law 評価族での生成された H¹ 比較の同型性と同値。 -/
theorem safe_iff_all.{t,j} :
    P.Safe k ↔ ∀ (L : Type s) [Finite L] (W : L → Type t) (D : ReadingData.{s,t,j} S L W)
      (h : Sufficient D.value P.coarse), IsIso (homologyMap (P.lawMap k D h) 1) := by
  constructor
  · exact fun hs _ _ _ D h => hs.law D h
  · intro h
    exact P.safe_of_indicators k fun A => h _ _ (indicator.{s,w,t,j} P.coarse A)
      (indicator_sufficient P.coarse A)

/-- 定理20.13 で評価式の値の型も有限なものに限っても必要十分性は保たれる。 -/
theorem safe_iff_finite.{t,j} :
    P.Safe k ↔ ∀ (L : Type s) [Finite L] (W : L → Type t) [∀ l, Finite (W l)]
      (D : ReadingData.{s,t,j} S L W) (h : Sufficient D.value P.coarse),
        IsIso (homologyMap (P.lawMap k D h) 1) := by
  constructor
  · exact fun hs _ _ _ _ D h => hs.law D h
  · intro h
    exact P.safe_of_indicators k fun A => h _ _ (indicator.{s,w,t,j} P.coarse A)
      (indicator_sufficient P.coarse A)

end
end SHIGURE.LawSupport.Primitive
