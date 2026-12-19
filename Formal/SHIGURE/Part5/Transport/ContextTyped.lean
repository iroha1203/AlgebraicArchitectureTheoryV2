import Formal.SHIGURE.Part5.Transport.SolutionAdmissible

/-!
# 設定14.9(4)　各型の可換式と候補・証人

## Implementation notes

同記号の規則の二経路について、型ごとの等式とパラメータの等式を
分ける。証人の対については各葉の式を使い、生成記録については
定義8.1 の式の再帰と候補評価の輸送を使う。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {A B C D : RuleData.{u,v} S}
    {f : RuleMap A B} {g : RuleMap B D} {k : RuleMap A C} {l : RuleMap C D}

/-- 設定14.9(4) の型と規則パラメータの条件。 -/
structure Typed (f : RuleMap A B) (g : RuleMap B D) (k : RuleMap A C) (l : RuleMap C D) :
    Prop where
  /-- 出力型を含む各型の等式。 -/
  data (i : S.TypeName) (x : A.Data i) : g.onData i (f.onData i x) = l.onData i (k.onData i x)
  /-- 規則適用に使うパラメータの等式。 -/
  parameter (r : S.Rule) (p : A.Parameter r) :
    g.onParameter r (f.onParameter r p) = l.onParameter r (k.onParameter r p)

namespace Typed

variable (h : Typed f g k l)
include h

/-- 複数の証人を保持する場合も二つの経路の像が等しい。 -/
theorem witnesses (W : Witness S) (x : W.Value A) :
    W.map g (W.map f x) = W.map l (W.map k x) := by
  induction W with
  | empty => rfl
  | atom i => exact h.data i x
  | pair a b ha hb =>
    obtain ⟨x,y⟩ := x
    rw [Witness.map_pair,Witness.map_pair,Witness.map_pair,Witness.map_pair,ha,hb]

/-- 宣言制限や係数変更を行う順序によらず同じ閉式が得られる。 -/
theorem expression {i : S.TypeName} (t : RuleExpr A i) :
    g.expression (f.expression t) = l.expression (k.expression t) := by
  induction t with
  | app r p args ih =>
    change RuleExpr.app r (g.onParameter r (f.onParameter r p))
      (fun j => g.expression (f.expression (args j))) =
      RuleExpr.app r (l.onParameter r (k.onParameter r p))
        (fun j => l.expression (k.expression (args j)))
    rw [h.parameter,funext ih]

/-- 適用域を満たす候補として一致する。 -/
theorem candidate {i : S.TypeName} (t : RuleCandidate A i) :
    g.candidate (f.candidate t) = l.candidate (k.candidate t) :=
  Subtype.ext (h.expression t.val)

/-- 二つの候補を評価すると、どちらも同じ輸送後の記録を返す。 -/
theorem candidate_value {i : S.TypeName} (t : RuleCandidate A i) :
    (g.candidate (f.candidate t)).eval = l.onData i (k.onData i t.eval) := by
  rw [h.candidate,RuleMap.eval_candidate,RuleMap.eval_candidate]

end Typed
end SHIGURE.Transport.Solution
