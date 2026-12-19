import Formal.SHIGURE.Part3.SemanticChanges.OperationWordExamples

/-!
# 例14.8　分割台帳の読み取りと内部表示

## Implementation notes

第7章の分割台帳では compact の第1成分への係数が正の向きである。
ここではその係数を -1 とし、apply の第1成分への係数を 1 とする。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.SemanticChanges.Ledger
universe u
namespace SHIGURE.Transport.Account

variable {R : Type u} [CommRing R]

/-- 先頭の成分だけに入金する。 -/
def deposit (x : R × R) (a : R) : R × R := (x.1 + a,x.2)

/-- 第一成分から第二成分への振り替え。 -/
def transfer (x : R × R) (t : R) : R × R := (x.1 - t,x.2 + t)

/-- 公開量を第一成分にまとめる内部表示の変更。 -/
def collect (x : R × R) : R × R := (splitRead R x,0)

/-- 例7.3 の操作の特殊化が分割台帳の apply。 -/
theorem apply_eq (x : R × R) (a : R) :
    (split R 1 (-1)).step (s := .state) (t := .state) (.apply a) x =
      Part.some (deposit x a) := by
  simp [split,deposit]

/-- 例7.3 の compact も同じ係数で実現される。 -/
theorem compact_eq (x : R × R) (t : R) :
    (split R 1 (-1)).step (s := .state) (t := .state) (.compact t) x =
      Part.some (transfer x t) := by
  simp [split,transfer,sub_eq_add_neg]

/-- 状態の射影は単一台帳への入金を保つ。 -/
theorem read_deposit (x : R × R) (a : R) :
    splitRead R (deposit x a) = splitRead R x + a := add_right_comm x.1 a x.2

/-- 振り替えの前後で公開量は変わらない。 -/
theorem read_transfer (x : R × R) (t : R) :
    splitRead R (transfer x t) = splitRead R x := by
  change (x.1 - t) + (x.2 + t) = _
  rw [← add_assoc,add_right_comm,sub_add_cancel]
  rfl

/-- 変更は read を保存する。 -/
theorem read_collect (x : R × R) : splitRead R (collect x) = splitRead R x := add_zero _

/-- 内部表示の変更は冪等。 -/
theorem idempotent (x : R × R) : collect (collect x) = collect x :=
  Prod.ext (read_collect x) rfl

/-- 変更は apply とも可換。 -/
theorem collect_deposit (x : R × R) (a : R) :
    collect (deposit x a) = deposit (collect x) a := Prod.ext (read_deposit x a) rfl

/-- compact は変更後には恒等として作用する。 -/
theorem collect_transfer (x : R × R) (t : R) :
    collect (transfer x t) = collect x := Prod.ext (read_transfer x t) rfl

end SHIGURE.Transport.Account
