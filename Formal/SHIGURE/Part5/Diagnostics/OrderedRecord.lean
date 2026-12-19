import Formal.SHIGURE.Part5.Diagnostics.OrderedRename
import Formal.SHIGURE.Part1.NameOnlyFullExamples
import Formal.SHIGURE.Part5.Transport.RenameExample
import Formal.SHIGURE.Part5.Transport.Observation

/-!
# 構成16.2a　入力・関係・値グラフの実例

## Implementation notes

量の異なる入力を二つ取り、同じモデルで明示された関係の入力と部分操作の定義域を併せて参照する。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

namespace Concrete
open SHIGURE.NameOnlyFullExamples

/-- 構成16.2a の実例。一変数の関係式。 -/
def test : Formula fixedSignature [()] := .atom (.rel () (fun i => i))

/-- 構成16.2a の実例。関係式から同じ関係式への必須 Law を課す表示。 -/
def presentation : PrimitivePresentation.{0} where
  signature := fixedSignature
  laws := ⟨Unit, fun _ => ⟨[()], test, test⟩, fun _ => .required⟩
  derived _ h := by cases h

/-- 構成16.2a の実例。量の事実を二つ読み出す語彙。 -/
def lang : Vocabulary Empty where
  P := presentation
  expanded _ := rfl
  V := fixedSignature
  embed := ⟨.identity _, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩
  coeff := Empty.elim
  output _ := ()
  typed _ := rfl
  Index := Bool
  label _ := .quantity ()

/-- 構成16.2a の実例。第1章の Bool の実データを使う底。 -/
def origin : Base (fun _ : Empty => ℤ) where
  lang := lang
  data := lang.embed.val.restrict fixedData
  fixed i := nomatch i

/-- 構成16.2a の実例。二値の否定を読む量のグラフ。 -/
def entry (b : Bool) : EvaluationAtom fixedData := .quantity () (tuple b) (!b) rfl

/-- 構成16.2a の実例。構成14.4 の実現と指定された二つの事実。 -/
def record : Total (fun _ : Empty => ℤ) (native Empty) where
  base := origin
  obj := ⟨lang, ⟨fixedData, by intro i x h; exact h⟩⟩
  frame := Iso.refl _
  same := rfl
  fixed := rfl
  scalar i := nomatch i
  atom := ⟨entry, by
    intro x y h
    have he : (!x) = (!y) := eq_of_heq (EvaluationAtom.quantity.inj h).2.2
    simpa using congrArg Bool.not he⟩
  labelled _ := rfl

/-- 構成16.2a の実例。偽の入力で成立する関係。 -/
def relation : EvaluationAtom fixedData := .relation () (tuple false) rfl

/-- 構成16.2a の実例。偽の入力で定義された部分操作のグラフ。 -/
def partialFact : EvaluationAtom fixedData := .partialGraph () ⟨tuple false, rfl⟩ false rfl

/-- 構成16.2a の実例。関係を満たす入力の記録。 -/
def witness : Witness fixedData (t := ()) test Assignment.empty := ⟨false, rfl⟩

/-- 構成16.2a の実例。真の入力では関係と定義域のどちらも成立しないこと。 -/
theorem fails : tuple true ∉ fixedData.relation () ∧
    tuple true ∉ fixedData.partialDomain () ∧ ¬ test.Holds fixedData (tuple true) :=
  ⟨(by decide : true ≠ false), (by decide : true ≠ false), (by decide : true ≠ false)⟩

/-- 構成16.2a の実例。二つの入力名を交換すると同じ名前には留まらないこと。 -/
theorem moved :
    let t := Native.canonical record (Rename.iso origin Rename.Pair.swap)
    Rename.facts t.lift (entry true) = t.target.atom false ∧
      Rename.facts t.lift (entry true) ≠ t.target.atom true := by
  intro t
  have h := Rename.apply_name record Rename.Pair.swap true
  exact ⟨h, fun k => Bool.false_ne_true (t.target.atom.injective (h.symm.trans k))⟩

/-- 構成16.2a の実例。関係式の入力側の評価から作る診断データ。 -/
def data : ReadingData Bool Unit (fun _ => Prop) where
  Expr _ := LawSide
  expr _ := .input
  eval _ side b := (LawSide.formula (presentation.laws.statement ()) side).Holds
    fixedData (tuple b)

/-- 構成16.2a の実例。宣言と指定式の支持。 -/
def refs (b : Bool) : Set (Declaration presentation) :=
  {Declaration.ofFact (entry b), Declaration.ofFact relation, Declaration.ofFact partialFact,
    Declaration.law ()} ∪ Declaration.formulaSupport test

/-- 構成16.2a の実例。原始観測値。 -/
def rawValue (b : Bool) := Native.observe record () (tuple b)
end Concrete

end SHIGURE.Diagnostic.Refinement
