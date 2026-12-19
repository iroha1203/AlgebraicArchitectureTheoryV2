import Formal.SHIGURE.Part5.Diagnostics.Cells
import Formal.SHIGURE.Part5.Diagnostics.LawRead
import Formal.SHIGURE.Part1.ContextExamples

/-!
# 定義16.1　第3章の評価とループの支持

## Implementation notes

同じ宣言に対する二つの構造で、逆の Law の真偽を読む。面で同じループが三度現れる一頂点系を用い、支持の整合と不整合を比較する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Example

open SHIGURE.Chapter3.OmittedLaw

/-- 第3章の逆の Law を二つの構造で読む。 -/
def test : ReadingData Bool Unit (fun _ => Prop) where
  Expr _ := Unit
  expr _ := ()
  eval _ _ x := inverseLaw.Holds (if x then identities else constants)

/-- 全情報を保つ読み出しは十分。 -/
theorem exact_read : Sufficient test.value id := fun _ _ _ h => congrArg _ h

/-- 一点への読み出しでは二つの評価が区別できない。 -/
theorem insufficient : ¬ Sufficient test.value (fun _ => ()) := by
  intro h
  have e : inverseLaw.Holds identities = inverseLaw.Holds constants := h () true false rfl
  exact constants_fail_inverseLaw (e.mp identities_hold_inverseLaw)

/-- 一頂点で同じループを三辺に使う。 -/
def loop : Cells where
  V := Unit
  E := Unit
  F := Unit
  s := id
  t := id
  e01 := id
  e02 := id
  e12 := id
  v0 _ := rfl
  v1 _ := rfl
  v2 _ := rfl

/-- 第3章の評価の実現値を支持に取る。 -/
def supported := Support.generated loop (fun _ => Set.range (test.value ()))

/-- 同じ辺の異なる出現にも支持が降りる。 -/
theorem supported_mono : supported.FaceMono := Support.generated_mono _

/-- 全ての頂点で読み出しを欠くのに辺で読めるとするデータ。 -/
def unsupported : Support loop Prop :=
  ⟨fun _ => ∅, fun _ => Set.range (test.value ()), fun _ => ∅⟩

/-- 辺の読み出しが始点にないため単調性に反する。 -/
theorem unsupported_fails : ¬ unsupported.FaceMono :=
  fun h => h.src () (show test.value () true ∈ unsupported.e () from ⟨true, rfl⟩)

end SHIGURE.Diagnostic.Example
