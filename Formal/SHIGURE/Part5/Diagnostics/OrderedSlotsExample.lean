import Formal.SHIGURE.Part5.Diagnostics.OrderedRows
import Formal.SHIGURE.Part5.Diagnostics.OrderedRecordCover

/-!
# 構成16.2a　量の入力を含まない記録

## Implementation notes

同じ二値の構造で、関係を満たす入力の記録に Law の前件の入力を加える。追加の量の参照は生じない。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

namespace Concrete
open SHIGURE.NameOnlyFullExamples

/-- 構成16.2a の関係と Law だけを読む例。 -/
def slots (_ : Bool) : Bool → Slot record
  | false => .evidence test
  | true => .law ()

/-- 構成16.2a の関係を満たす代入は固定し、Law 入力だけを変える。 -/
def samples (b : Bool) : Entries slots b
  | false => ⟨tuple false, rfl⟩
  | true => tuple b

/-- 構成16.2a の Law 入力の選択。関係式は一方だけで成立する。 -/
theorem samples_test : test.Holds fixedData (samples false true) ∧
    ¬ test.Holds fixedData (samples true true) := ⟨rfl, fails.2.2⟩

/-- 構成16.2a の支持に Law を加え、無関係な量の宣言は加えない。 -/
theorem samples_refs (s : Bool) :
    rowRefs slots samples s = Declaration.formulaSupport (P := presentation) test ∪
      {Declaration.law ()} := by
  ext d
  rw [rowRefs, Set.mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    cases j
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

/-- 構成16.2a の比較への入口。定理14.5 の同型に沿う参照の像を実際の行で計算する。 -/
theorem samples_move (s : Bool) :
    let e := (Native.canonical record (Rename.iso origin Rename.Pair.swap)).lift
    rowRefs (moveSlots e slots) (fun b => rowEquiv e slots b (samples b)) s =
      Exact.declarations (voc e) '' rowRefs slots samples s :=
  rowRefs_move _ _ _ _

end Concrete

end SHIGURE.Diagnostic.Refinement
