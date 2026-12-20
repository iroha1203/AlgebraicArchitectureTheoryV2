import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Primitive
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Safe

/-!
# 20.6 節　面を含む有限セル系における全支持安全性の有限判定

## Implementation notes

粗い側の値集合の冪集合を使い、各可視制限で核と像の二つの検査を行う。
定理20.13 で正当性を全ての十分な有限 Law 評価族に移すため、族自体を
列挙する必要はない。失敗した支持は指示関数を使う反例にそのまま渡せる。
-/

namespace SHIGURE.LawSupport.FaceTest

open CategoryTheory Diagnostic HomologicalComplex
universe s u v w r

variable (k : Type r) [Field k] {K M : Cells.{u}} {S : Type s} {T : Type v} {U : Type w}
  [Fintype U] (P : Primitive S T U K M)

/-- 20.6 節。任意の支持部分集合での条件を有限表の走査に直す。 -/
theorem safe_iff_finset : P.Safe k ↔ ∀ A : Finset U, Function.Bijective (P.one k A) := by
  constructor
  · exact fun h A => h A
  · intro h A
    classical
    rw [← Set.coe_toFinset A]
    exact h _

variable [DecidableEq k] [Fintype T] [DecidableEq U] (b : Table P.left) (c : Table P.right)

/-- 20.6 節。有限のセル表と支持表から定理20.13 の安全性を判定する。 -/
def testSafe : Decidable (P.Safe k) :=
  letI : DecidablePred (fun A : Finset U => Function.Bijective (P.one k A)) :=
    testAt k P b c
  decidable_of_iff _ (safe_iff_finset k P).symm

/-- 20.6 節。全ての十分な有限 Law 評価族について一次診断比較が同型か判定する。 -/
def testLaws.{t,j} : Decidable (∀ (L : Type s) [Finite L] (W : L → Type t)
    (D : ReadingData.{s,t,j} S L W) (h : Sufficient D.value P.coarse),
      IsIso (homologyMap (P.lawMap k D h) 1)) :=
  letI := testSafe k P b c
  decidable_of_iff _ (P.safe_iff_all k)

/-- 20.6 節。検査で失敗した支持部分集合を全て列挙する。 -/
def failures : Finset (Finset U) :=
  letI : DecidablePred (fun A : Finset U => Function.Bijective (P.one k A)) :=
    testAt k P b c
  Finset.univ.filter fun A => ¬ Function.Bijective (P.one k A)

/-- 20.6 節の失敗集合には非同型の支持が過不足なく入る。 -/
theorem mem_failures (A : Finset U) :
    A ∈ failures k P b c ↔ ¬ Function.Bijective (P.one k A) := by
  simp only [failures, Finset.mem_filter, Finset.mem_univ, true_and]

/-- 20.6 節の有限検査で反例が生成されることと、安全でないことは同値。 -/
theorem failures_nonempty : (failures k P b c).Nonempty ↔ ¬ P.Safe k := by
  rw [safe_iff_finset, not_forall]
  exact exists_congr fun _ => mem_failures k P b c _

end SHIGURE.LawSupport.FaceTest
