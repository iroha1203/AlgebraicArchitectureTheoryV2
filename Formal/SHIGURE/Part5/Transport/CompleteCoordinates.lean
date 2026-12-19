import Formal.SHIGURE.Part5.Transport.CompleteTest

/-!
# 系14.10a　各型と規則の解釈の共役

## Implementation notes

構成14.4 の同じ名前による再添字づけで規則の型名自体を共通化する。
各入力とパラメータには可逆な座標の変更を使う。
定義域は独立な式で取り直し、両向きの解釈の可換性を計算する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
variable {S : RuleShape.{u}} {R : RuleData.{u,v} S}

/-- 型付きの原始成分の対応。適用域は元の部分集合を記述する式で与える。 -/
structure Coordinates (R : RuleData.{u,v} S) where
  /-- 対応先の各型。 -/
  data : S.TypeName → Type v
  /-- 対応先の規則パラメータ。 -/
  param : S.Rule → Type v
  /-- 各型の座標変換。 -/
  t : ∀ i, R.Data i ≃ data i
  /-- 各規則のパラメータの座標変換。 -/
  p : ∀ r, R.Parameter r ≃ param r
  /-- 適用域を記述する原始式。 -/
  test : ∀ r, Test (R.Parameter r × ((i : Fin (S.arity r)) → R.Data (S.inputType r i)))
  /-- 元の規則の適用域を記述すること。 -/
  describes : ∀ r, (test r).holds = R.domain r

namespace Coordinates
variable (C : Coordinates R)

/-- 規則のパラメータと入力の組の輸送。 -/
def tuple (r : S.Rule) :
    R.Parameter r × ((i : Fin (S.arity r)) → R.Data (S.inputType r i)) ≃
      C.param r × ((i : Fin (S.arity r)) → C.data (S.inputType r i)) :=
  Equiv.prodCongr (C.p r) (Equiv.piCongrRight fun _ => C.t _)

/-- 各規則の適用域を輸送先の原始データで計算する。 -/
def region (r : S.Rule) := ((C.test r).move (C.tuple r)).holds

/-- 適用域の保存と反映。 -/
theorem region_iff (r : S.Rule) (x) : C.tuple r x ∈ C.region r ↔ x ∈ R.domain r := by
  rw [← C.describes r]
  exact (C.test r).move_iff _ x

/-- 適用域を満たす組の座標変換。 -/
def allowed (r : S.Rule) : R.domain r ≃ C.region r :=
  (C.tuple r).subtypeEquiv (fun x => (C.region_iff r x).symm)

/-- 目標の規則を、適用域上での共役で定義する。 -/
def target : RuleData S where
  Data := C.data
  Parameter := C.param
  domain := C.region
  interpret r y := C.t _ (R.interpret r ((C.allowed r).symm y))

/-- 共役の中間の逆写像は各入力で消える。 -/
def forward : RuleMap R C.target where
  onData i := C.t i
  onParameter r := C.p r
  domain_mem r x := (C.allowed r x).property
  interpret_comm r x :=
    congrArg (fun y => C.t _ (R.interpret r y)) ((C.allowed r).symm_apply_apply x).symm

/-- 逆向きに各原始成分を戻す規則の写像。 -/
def backward : RuleMap C.target R where
  onData i := (C.t i).symm
  onParameter r := (C.p r).symm
  domain_mem r x := ((C.allowed r).symm x).property
  interpret_comm r x := (C.t _).symm_apply_apply (R.interpret r ((C.allowed r).symm x))

/-- 候補の記述も元に戻る。 -/
theorem back_candidate {i : S.TypeName} (x : RuleCandidate R i) :
    C.backward.candidate (C.forward.candidate x) = x := by
  apply Subtype.ext
  change C.backward.expression (C.forward.expression x.val) = x.val
  generalize x.val = expr
  clear x
  induction expr with
  | app r p args ih =>
    change RuleExpr.app r ((C.p r).symm (C.p r p))
      (fun j => C.backward.expression (C.forward.expression (args j))) = _
    rw [Equiv.symm_apply_apply,funext ih]

/-- 目標の候補から出発しても元に戻る。 -/
theorem forth_candidate {i : S.TypeName} (x : RuleCandidate C.target i) :
    C.forward.candidate (C.backward.candidate x) = x := by
  apply Subtype.ext
  change C.forward.expression (C.backward.expression x.val) = x.val
  generalize x.val = expr
  clear x
  induction expr with
  | app r p args ih =>
    change RuleExpr.app r (C.p r ((C.p r).symm p))
      (fun j => C.forward.expression (C.backward.expression (args j))) = _
    rw [Equiv.apply_symm_apply,funext ih]

end Coordinates
end SHIGURE.Transport.Solution.Complete
