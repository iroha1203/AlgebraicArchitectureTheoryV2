import Formal.SHIGURE.Part5.Transport.SetUnit
import Formal.SHIGURE.Part5.Transport.SetExistence

/-!
# 構成14.6b　等式を変えたときの商の検査

## Implementation notes

同じ一つの sort で同じ2点集合を使う。変数の自己等式では生成元が区別される。
二変数を同一視する等式に変えると、二元は商の中で実際に一致する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Equational.Existence

/-- 構成14.6b の自己等式の理論に部分操作記号がないことを PEmpty から得る。 -/
local instance : IsEmpty diagonal.{0}.signature.Partial := inferInstanceAs (IsEmpty PEmpty)
/-- 構成14.6b の自己等式の理論に関係記号がないことを PEmpty から得る。 -/
local instance : IsEmpty diagonal.{0}.signature.Rel := inferInstanceAs (IsEmpty PEmpty)
/-- 構成14.6b の集合の理論に部分操作記号がないことを PEmpty から得る。 -/
local instance : IsEmpty sets.{0}.signature.Partial := inferInstanceAs (IsEmpty PEmpty)
/-- 構成14.6b の集合の理論に関係記号がないことを PEmpty から得る。 -/
local instance : IsEmpty sets.{0}.signature.Rel := inferInstanceAs (IsEmpty PEmpty)

/-- 集合の理論から変数の自己等式だけを課す理論への解釈。 -/
def keep : Interpretation sets.{0} diagonal :=
  SignatureNames.toInterpretation (SignatureNames.identity signature)

/-- 二元が区別される目標モデル。 -/
def target : Model diagonal.{0} := by
  refine ⟨(ofType Bool).obj, ?_⟩
  intro l
  exact (Law.holds_equality_totalValue_iff _ _ _).mpr fun _ => rfl

/-- 変数にどちらの葉を代入しても、葉と自身は生成対になる。 -/
theorem accepts (b : Bool) :
    Relation keep (keep.pullback.obj target) PUnit.unit
      (gen keep (keep.pullback.obj target) PUnit.unit b) (gen keep (keep.pullback.obj target) PUnit.unit b) :=
  Relation.law (i := keep) (A := keep.pullback.obj target) PUnit.unit (Γ := [PUnit.unit])
    (.var .here) (.var .here) rfl
    (.cons (gen keep (keep.pullback.obj target) PUnit.unit b) .empty)

/-- 異なる二つの葉を余単位が区別する。 -/
theorem separated :
    image keep (keep.pullback.obj target) PUnit.unit false ≠ image keep (keep.pullback.obj target) PUnit.unit true := by
  intro h
  have e : false = true := ((counit_apply keep accepted target PUnit.unit false).symm.trans
    (congrArg (((adjunction keep accepted).counit.app target).hom.onSort PUnit.unit) h)).trans
      (counit_apply keep accepted target PUnit.unit true)
  cases e

/-- 異なる二つの葉は生成対にならない。 -/
theorem rejects : ¬ Relation keep (keep.pullback.obj target) PUnit.unit
    (gen keep (keep.pullback.obj target) PUnit.unit false) (gen keep (keep.pullback.obj target) PUnit.unit true) :=
  fun h => separated (identifies keep (keep.pullback.obj target) h)

/-- 二変数の等式を全ての代入に要求する理論。 -/
def thin : Theory.{0} where
  signature := signature
  LawName := PUnit
  law _ := Law.equality (Γ := [PUnit.unit,PUnit.unit]) (.var .here) (.var (.there .here))

/-- 構成14.6b の二変数の等式を課す理論に部分操作記号がないことを PEmpty から得る。 -/
local instance : IsEmpty thin.signature.Partial := inferInstanceAs (IsEmpty PEmpty)
/-- 構成14.6b の二変数の等式を課す理論に関係記号がないことを PEmpty から得る。 -/
local instance : IsEmpty thin.signature.Rel := inferInstanceAs (IsEmpty PEmpty)

/-- 二変数の等式を加える解釈。 -/
def identify : Interpretation sets thin :=
  SignatureNames.toInterpretation (SignatureNames.identity signature)

/-- 二変数の等式は全ての生成元を商で同一視する。 -/
theorem merged :
    image identify (ofType Bool) PUnit.unit false = image identify (ofType Bool) PUnit.unit true :=
  identifies identify (ofType Bool) (Relation.law (i := identify) (A := ofType Bool)
    PUnit.unit (Γ := [PUnit.unit,PUnit.unit]) (.var .here) (.var (.there .here)) rfl
    (.cons (gen identify (ofType Bool) PUnit.unit false)
      (.cons (gen identify (ofType Bool) PUnit.unit true) .empty)))

end SHIGURE.Transport.Equational.Existence
