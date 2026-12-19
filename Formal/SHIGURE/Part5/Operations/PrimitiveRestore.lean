import Formal.SHIGURE.Part5.Operations.PrimitiveAction

/-!
# 定理16.13　頂点補正から原始操作への復元

## Implementation notes

構成16.12 の原点表示で各局所状態を `Moves R` の元とする。
補正が既に商群にある段階では各頂点で `Quotient.out` により有限台の整数係数を選べる。
これは代表元の非計算的な選択で、ラベルごとの代表を経由すると必要になる関係完全性を使わない。
台を列挙して順に加算することで、選んだ係数が実際に局所状態へ与える作用を確認する。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Operation

variable {S L : Type u} (R : L × S → L × S → Prop)

/-- 構成16.12 の作用 `act` の単位則。任意の原始関係と局所状態に適用できる。 -/
theorem act_zero (x : Moves R) : act R x 0 = x := by
  rw [act, map_zero, add_zero]

/-- 構成16.12 の作用 `act` の合成則。二つの有限台整数係数を順に実行する。 -/
theorem act_add (x : Moves R) (m n : L × S →₀ ℤ) :
    act R x (m + n) = act R (act R x m) n := by
  rw [act, map_add, ← add_assoc]
  rfl

/-- 構成16.12 の作用 `act` は整数係数の符号を変えると任意の局所状態を元に戻す。 -/
theorem act_neg_cancel (x : Moves R) (n : L × S →₀ ℤ) :
    act R (act R x n) (-n) = x := by
  rw [← act_add, add_neg_cancel, act_zero]

/-- 構成16.12 の `step` の API。商写像は原始操作一つの整数係数をその操作の整数倍に送る。 -/
theorem mkQ_single (p : L × S) (k : ℤ) :
    (differences R).mkQ (single p k) = k • step R p := by
  rw [step, ← map_smul, smul_single_one]

/-- 定理16.13 の復元に使う `act` の表示。構成16.12 の任意の原始関係で、
有限台整数係数の作用は各生成元の整数倍の和を加える。 -/
theorem act_eq_sum (x : Moves R) (n : L × S →₀ ℤ) :
    act R x n = x + ∑ p ∈ n.support, n p • step R p := by
  have h : (∑ p ∈ n.support, single p (n p)) = n := Finsupp.sum_single n
  have e := congrArg (differences R).mkQ h
  simp only [map_sum, mkQ_single] at e
  rw [act, e]

/-- 定理16.13 の復元に使う `act` の逐次表示。構成16.12 の可換群で、
有限台の各原始操作を指定された整数回ずつ実行する。 -/
theorem act_eq_foldl (x : Moves R) (n : L × S →₀ ℤ) :
    act R x n = n.support.toList.foldl (fun y p => y + n p • step R p) x := by
  have run (ps : List (L × S)) (y : Moves R) :
      ps.foldl (fun z p => z + n p • step R p) y =
        y + (ps.map fun p => n p • step R p).sum := by
    induction ps generalizing y with
    | nil => simp
    | cons p ps ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  rw [run, Finset.sum_map_toList, act_eq_sum]

variable {V : Type*}

/-- 定理16.13 の復元データ。与えられた頂点補正の各値から構成16.12 の
商の代表元を選ぶ。この選択は局所状態に依存しない。 -/
def restore (n : V → Moves R) (v : V) : L × S →₀ ℤ := (n v).out

/-- 定理16.13 の `restore` の射影公式。構成16.12 の商で元の頂点補正を復元する。 -/
theorem mkQ_restore (n : V → Moves R) (v : V) :
    (differences R).mkQ (restore R n v) = n v :=
  Submodule.Quotient.mk_out (n v)

/-- 定理16.13 の実作用の復元。任意の頂点補正から選んだ整数係数を使えば、
構成16.12 の各頂点でどの局所状態にも同じ補正を加えられる。 -/
theorem act_restore (n : V → Moves R) (v : V) (x : Moves R) :
    act R x (restore R n v) = x + n v := by
  rw [act, mkQ_restore]

/-- 定理16.13 の原始整数生成操作の復元。任意の頂点補正に対し、
構成16.12 の原始操作を各頂点で順に実行すると全局所状態の族が補正どおりに移る。 -/
theorem foldl_restore (n : V → Moves R) (x : V → Moves R) :
    (fun v => (restore R n v).support.toList.foldl
      (fun y p => y + restore R n v p • step R p) (x v)) = x + n := by
  funext v
  rw [← act_eq_foldl, act_restore, Pi.add_apply]

end SHIGURE.Diagnostic.Operation
