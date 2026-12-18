import Formal.SHIGURE.Part1.ReadingExamples
import Formal.SHIGURE.Part5.Transport.Observation

/-!
# 設定14.1　記録した存在証人の検査

## Implementation notes

第1章の各座標で真偽を反転する reading 射を使う。二つの指定入力に
同時に等しい値を要求し、一致する場合としない場合を同じモデルで比較する。
-/

namespace SHIGURE.Transport.WitnessExample
open Chapter1.IndexedObservation

/-- 第1章の比較から実際の観測対象を取り出す。 -/
private def endpoint {a : Reading.{0,0,0,0}} (_ : ReadingComparison a a) := a

/-- すべての座標で二つの状態を持つ観測。 -/
private abbrev sample := endpoint all_sorts_comparison

/-- 第0座標で証人と各入力を比較する。 -/
private def both : Formula sample.presentation.signature [Nat.zero, Nat.zero, Nat.zero] :=
  .conj (.atom (.eq .here (.there .here))) (.atom (.eq .here (.there (.there .here))))

/-- 二つの入力を同じ型の組に入れる。 -/
private def pair (x y : Bool) : Assignment sample.structureData.carrier [Nat.zero, Nat.zero] :=
  Assignment.cons x (Assignment.cons y Assignment.empty)

/-- 入力が二つとも偽ならば、偽を記録できる。 -/
private def recorded : Witness sample.structureData both (pair false false) :=
  ⟨false, rfl, rfl⟩

/-- 元の値は偽であり、証人を輸送した値は真になる。 -/
theorem complement_witness :
    recorded.value = false ∧ (sendWitness all_sorts_comparison recorded).value = true :=
  ⟨rfl, rfl⟩

/-- 同じ入力に対して真を記録することはできない。 -/
theorem wrong_value :
    ¬ ∃ d : Witness sample.structureData both (pair false false), d.value = true := by
  rintro ⟨d, h⟩
  have hv : d.value = false := d.valid.1
  exact Bool.false_ne_true (hv.symm.trans h)

/-- 一方の入力を替えると、どの値を選んでも証人が存在しない。 -/
theorem no_witness : ¬ Nonempty (Witness sample.structureData both (pair false true)) := by
  rintro ⟨d⟩
  have hl : d.value = false := d.valid.1
  have hr : d.value = true := d.valid.2
  exact Bool.false_ne_true (hl.symm.trans hr)

end SHIGURE.Transport.WitnessExample
