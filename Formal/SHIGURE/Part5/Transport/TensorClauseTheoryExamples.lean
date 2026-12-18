import Formal.SHIGURE.Part5.Transport.TensorClauseTheory
import Formal.SHIGURE.Part5.Transport.TensorStageExamples

/-!
# 定理14.2　逐次代入を評価できる条件の例

## Implementation notes

同じ整数モデルで一段の翻訳を取り、グラフの機能性と指定された係数での
条件を別々に調べる。翻訳で出力に課す制約だけを零写像の核に換えると、
有理化が平坦な場合でも引き戻しは定義されない。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorDomainStructure TheoryPath

/-- 出力が零倍すれば消えるという制約。どの入力にも全ての整数を許す。 -/
def unrestrictedOutput : Translation unaryNames where
  rel := integerTranslation.rel
  graph _ := .ker (.smul 0 (.snd _ _))

/-- 零入力で 0 と 1 がともに許されるため、定理14.2 の許可解釈にならない。 -/
theorem unrestricted_not_unique :
    ¬ Function.Injective (project ((unrestrictedOutput.graph ()).eval (integerModel 1))) := by
  let D := (unrestrictedOutput.graph ()).eval (integerModel 1)
  have mem (y : ℤ) : (0,y) ∈ D := by
    change (0 : ℤ) * y = 0
    exact zero_mul _
  intro h
  have e : (⟨(0,(0 : ℤ)), mem 0⟩ : D) = ⟨(0,(1 : ℤ)), mem 1⟩ := h rfl
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (congrArg (fun z : D => (z.val.2 : ℤ)) e)

/-- 定理14.2 の一段の実例。元の図式での評価と有理化の検査の双方で
原始グラフの引き戻しと出力の制約を外した翻訳を区別できる。 -/
theorem theory_path_example :
    let F : Source ℤ ℚ (Discrete Unit) unary :=
      ⟨(Functor.const (Discrete Unit)).obj (integerModel 1), fun _ => stage_example.1.source⟩
    let p := step integerTranslation
    let q := step unrestrictedOutput
    (p.eval F.val).Dom ∧ (p.checked F).Dom ∧ ¬ (q.eval F.val).Dom ∧ ¬ (q.checked F).Dom := by
  intro F p q
  have c := stage_example.1
  have ok : (p.checked F).Dom :=
    ⟨fun _ => integer_unique 1, fun _ => c.target, fun _ => c.graph, fun _ => c.relation⟩
  have bad : ¬ (q.eval F.val).Dom := fun h => unrestricted_not_unique (h ⟨()⟩ ())
  exact ⟨(p.eval_checked F ok).fst, ok, bad, fun h => bad (q.eval_checked F h).fst⟩

end SHIGURE.Transport.TensorClause
