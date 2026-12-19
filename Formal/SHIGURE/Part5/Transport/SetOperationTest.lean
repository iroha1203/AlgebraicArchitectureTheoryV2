import Formal.SHIGURE.Part5.Transport.SetUnit
import Formal.SHIGURE.Part5.Transport.SetPair
import Formal.SHIGURE.Part1.NameOnlyModelReadout

/-!
# 構成14.6b　単項操作の翻訳関係

## Implementation notes

異なる二つの sort を結ぶ操作で、源の操作を適用してから葉にした項と、
入力の葉に目標の操作を付けた項を比較する。自由構造の段階と商の後を区別する。
-/

noncomputable section
namespace SHIGURE.Transport.Equational.Pair

/-- 構成14.6b の単項操作の例に関係記号がないことを Empty から得る。 -/
local instance : IsEmpty signature.emptyTheory.signature.Rel := inferInstanceAs (IsEmpty Empty)
/-- 構成14.6b の単項操作の例に部分操作記号がないことを Empty から得る。 -/
local instance : IsEmpty signature.emptyTheory.signature.Partial := inferInstanceAs (IsEmpty Empty)

/-- 二つの sort と一つの演算記号をそのまま保つ解釈。 -/
def translation : Interpretation signature.emptyTheory signature.emptyTheory :=
  SignatureNames.toInterpretation (SignatureNames.identity signature)

/-- 入力を先に葉にして翻訳項を評価したもの。 -/
def node (b : Bool) :=
  translated translation (raw translation bits.emptyModel) (.total ())
    ((arg b).map (gen translation bits.emptyModel))

/-- 翻訳前に演算した値を表す葉と、入力の葉に演算を付けた項は異なる。 -/
theorem distinct (b : Bool) : gen translation bits.emptyModel false b ≠ node b := by
  intro h
  change Word.leaf _ = Word.total _ _ at h
  cases h

/-- 同じ二つの項が翻訳関係によって商で等しくなる。 -/
theorem equal (b : Bool) :
    image translation bits.emptyModel false b =
      (project (closed translation bits.emptyModel)).onSort false (node b) :=
  identifies translation bits.emptyModel
    (Relation.total (i := translation) (A := bits.emptyModel) () (arg b))

end SHIGURE.Transport.Equational.Pair
