import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Function

/-!
# 定義16.1　Law 評価と十分な全射

## Implementation notes

式の指定と値を区別し、値を取る空間全体の有限性は求めない。各ラベルは添字と実際に現れる値を保持する。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic

variable {S L : Type u} {W : L → Type v} {T : Type*}

/-- 原始操作・量・Law の読み出し式を選んだ評価族。 -/
structure ReadingData (S L : Type u) (W : L → Type v) where
  /-- 読み出し式の型。 -/
  Expr : L → Type*
  /-- 各添字で指定した式。 -/
  expr : ∀ l, Expr l
  /-- 入力における評価。 -/
  eval : ∀ l, Expr l → S → W l

/-- 指定式の実際の評価。 -/
def ReadingData.value (D : ReadingData S L W) (l : L) : S → W l := D.eval l (D.expr l)

variable (value : ∀ l, S → W l) (q : S → T)

/-- 定義16.1 の十分性。全射性は別に要求する。 -/
def Sufficient : Prop := ∀ l x y, q x = q y → value l x = value l y

/-- 定義16.1 の実現値によるラベル。 -/
abbrev Label := Σ l, Set.range (value l)

/-- 十分な全射から読み出す降下値。 -/
def descend (hq : Function.Surjective q) (l : L) (t : T) : W l :=
  value l (hq t).choose

/-- 降下した値は元の評価を復元する。 -/
theorem descend_apply (hq : Function.Surjective q) (h : Sufficient value q) (l : L) (x : S) :
    descend value q hq l (q x) = value l x :=
  h l _ _ (hq (q x)).choose_spec

end SHIGURE.Diagnostic
