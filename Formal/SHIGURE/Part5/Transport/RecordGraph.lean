import Formal.SHIGURE.Part5.Transport.RecordObservation
import Formal.SHIGURE.Part5.Transport.RecordExample

/-!
# 系14.5a　操作記録の証人としての量の値グラフ

## Implementation notes

証人の型を第1章の原始評価事実とする。指定した事実の一覧から独立に
記録を追加し、同じ零線形写像を証人付き比較として使える場合と使えない場合を調べる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- テンソル実現の全ての入力・出力グラフを証人の候補にする。 -/
abbrev graphValues := Diagram.vertex row.projection (Discrete.mk ()) ⋙
  row.evaluation.observe ⋙ Total.underlying _ _ ⋙ Native.facts Empty

/-- グラフの像との一致を証人の保存とする。 -/
abbrev graphs := Witnesses.points graphValues

/-- 指定した入力 1 における実際の値グラフ。 -/
def graphSource : graphs.Elements := ⟨source.fst,reading.data.atom ()⟩

/-- 入力 0 の指定を持つ実現に、別途比較するグラフを一つ追加する。 -/
def graphTarget (z : EvaluationAtom raw) : graphs.Elements := ⟨(destination 0).fst,z⟩

/-- 比較の零線形写像により、入力も出力も零に移ったグラフが得られる。 -/
def graphZero : graphSource ⟶ graphTarget (zeroReading.data.atom ()) :=
  ⟨zeroRecord.val,row.evaluation.observation_fact zeroMap ()⟩

/-- 同じ射の上で元の入力のグラフを保持することはできない。 -/
theorem wrong_graph :
    ¬ ∃ m : graphSource ⟶ graphTarget (reading.data.atom ()), m.val = zeroRecord.val := by
  rintro ⟨m,h⟩
  have a : graphValues.map m.val graphSource.snd = reading.data.atom () := m.property
  rw [h] at a
  have b : zeroReading.data.atom () = reading.data.atom () := (show graphValues.map zeroRecord.val graphSource.snd = zeroReading.data.atom () from
    graphZero.property).symm.trans a
  change EvaluationAtom.quantity (A := raw) () zeroInput _ rfl =
    EvaluationAtom.quantity (A := raw) () input _ rfl at b
  have inj (x y : Assignment raw.carrier [()]) (h :
      EvaluationAtom.quantity (A := raw) () x _ rfl =
      EvaluationAtom.quantity (A := raw) () y _ rfl) : x = y := by cases h; rfl
  have eq := inj zeroInput input b
  exact Int.one_ne_zero (congrArg (fun x : Assignment raw.carrier [()] => (x.get .here : ℤ)) eq.symm)

/-- 同じ量のグラフが二回の輸送でも、直接の輸送でも比較の下で一致する。 -/
theorem transported_graph :
    let F := row.standard sign
    let H := row.standard (sign ≪≫ sign)
    let m := ((Record.lift graphs F).comparison (Record.lift graphs F)
      (Record.lift graphs H)).hom.app (Record.atBase graphSource)
    graphValues.map m.val.val (Record.move (Record.move graphSource F) F).snd =
      (Record.move graphSource H).snd := by
  intro F H m
  exact m.val.property

end SHIGURE.Transport.Exact.Integer
