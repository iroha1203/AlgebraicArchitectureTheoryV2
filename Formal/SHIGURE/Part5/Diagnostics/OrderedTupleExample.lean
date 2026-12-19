import Formal.SHIGURE.Part5.Diagnostics.OrderedTupleCompare
import Formal.SHIGURE.Part5.Diagnostics.OrderedRecordCover

/-!
# 構成16.2a　二値の実現での同時移送

## Implementation notes

量を読む位置に Bool を使い、同じ位置で Law 入力と部分操作のグラフ、関係を満たす代入を記録する。位置は保ち、入力名を交換する。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

namespace Concrete

open SHIGURE.NameOnlyFullExamples

/-- 構成16.2a の二値の実モデルでの記録。 -/
def row (b : Bool) : Tuple record () () test :=
  (partialFact, tuple b, tuple b, ⟨Assignment.cons witness.value .empty, witness.valid⟩)

/-- 構成16.2a の実例で関係式の真偽は二つの入力で異なる。 -/
theorem distinguishes_law :
    (tupleData (X := record) () () test row).value ⟨false⟩ false ∧
    ¬ (tupleData (X := record) () () test row).value ⟨false⟩ true := ⟨rfl, fails.2.2⟩

/-- 構成16.2a の全記録の同時移送。構成14.4 の名前の交換では、同じ部分操作の
グラフを運び、量の値は同じ底同型で移り、関係式の真偽が両側で一致する。 -/
theorem row_map (b : Bool) :
    let t := Native.canonical record (Rename.iso origin Rename.Pair.swap)
    let e := t.lift
    let m := tupleEquiv e () () test (row b)
    m.1 = Rename.facts e partialFact ∧
      Native.observe t.target (e.hom.map.lang.names.onQuantity ()) m.2.1 =
        Base.pointEquiv ((Total.projection _ _).mapIso e) (rawValue b) ∧
      ((e.hom.map.lang.names.formula test).Holds t.target.obj.model.obj m.2.2.2.val) := by
  intro t e m
  exact ⟨tupleEquiv_fact e () () test (row b), tupleEquiv_observe e () () test (row b),
    m.2.2.2.property⟩

end Concrete

end SHIGURE.Diagnostic.Refinement
