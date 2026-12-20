import Formal.SHIGURE.Part2.Marked.UniversalOperations

/-!
# 構成D.7・16.31　入力を一つ残す原始線形式

## Implementation notes

第6章の型付き位置と閉項を使う。同じ sort が複数回現れると変数の型だけでは
代入箇所が決まらないため、位置を一つ選び、それ以外の位置だけに閉項を指定する。
演算ごとの始域と終域を型に含め、自己準同型を取る直前まで異なる sort を許す。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

/-- 構成D.7 の原始単項演算と代入、合成、和、基礎環のスカラー倍から得る式。 -/
inductive Unary (k : Type u) (sig : Signature.{u}) : sig.SortType → sig.SortType → Type u
  /-- 一つの位置を残し、残りには 0 項から生成した切断を指定する。 -/
  | slot (e : PrimitiveSymbol sig) (i : TensorPosition (primitiveArity e).inputs)
      (args : ∀ j : TensorPosition (primitiveArity e).inputs, j ≠ i → PolynomialTerm k sig [] j.1) :
      Unary k sig i.1 (primitiveArity e).output
  /-- 前の式の終域から始まる式を続ける。 -/
  | comp {a b d} : Unary k sig a b → Unary k sig b d → Unary k sig a d
  /-- 同じ型の線形式を加える。 -/
  | add {a b} : Unary k sig a b → Unary k sig a b → Unary k sig a b
  /-- 基礎環からのスカラー倍。 -/
  | smul {a b} : k → Unary k sig a b → Unary k sig a b

variable {k R : Type u} [CommRing k] [CommRing R] {sig : Signature.{u}}
    (c : k →+* R) (A : TensorStructure R sig)

/-- 構成D.7 の固定引数の評価。可変位置の一時的な零は評価時に必ず上書きする。 -/
def fixedArgs (e : PrimitiveSymbol sig) (i : TensorPosition (primitiveArity e).inputs)
    (args : ∀ j : TensorPosition (primitiveArity e).inputs, j ≠ i → PolynomialTerm k sig [] j.1)
    (j : TensorPosition (primitiveArity e).inputs) : A.carrier j.1 := by
  classical
  exact if h : j = i then 0 else (args j h).eval c A (fun z => by cases z with | mk _ v => cases v)

/-- 構成D.7 の第6章の多重線形写像による評価。 -/
def Unary.eval : ∀ {a b}, Unary k sig a b → A.carrier a →ₗ[R] A.carrier b := by
  classical
  exact fun {a b} t => by
    induction t with
    | slot e i args => exact (primitiveOperation R A e).toLinearMap (fixedArgs c A e i args) i
    | comp _ _ f g => exact g.comp f
    | add _ _ f g => exact f + g
    | smul r _ f => exact c r • f

variable {a b d : sig.SortType}

/-- 構成D.7 の固定位置で読む値は指定した閉項の評価。 -/
theorem fixedArgs_of_ne (e : PrimitiveSymbol sig) (i : TensorPosition (primitiveArity e).inputs)
    (args : ∀ j : TensorPosition (primitiveArity e).inputs, j ≠ i → PolynomialTerm k sig [] j.1)
    (j : TensorPosition (primitiveArity e).inputs) (h : j ≠ i) :
    fixedArgs c A e i args j =
      (args j h).eval c A (fun z => by cases z with | mk _ v => cases v) := by
  rw [fixedArgs, dif_neg h]

open Classical in
/-- 構成D.7 の指定位置だけを関数更新で入れ替え、元の演算を適用する。 -/
theorem Unary.eval_slot (e : PrimitiveSymbol sig) (i : TensorPosition (primitiveArity e).inputs)
    (args : ∀ j : TensorPosition (primitiveArity e).inputs, j ≠ i → PolynomialTerm k sig [] j.1)
    (v : A.carrier i.1) :
    (Unary.slot e i args).eval c A v =
      primitiveOperation R A e (Function.update (fixedArgs c A e i args) i v) := rfl

/-- 構成D.7 の型の合う合成の評価。 -/
theorem Unary.eval_comp (p : Unary k sig a b) (q : Unary k sig b d) :
    (p.comp q).eval c A = (q.eval c A).comp (p.eval c A) := rfl

/-- 構成D.7 の線形式の和の評価。 -/
theorem Unary.eval_add (p q : Unary k sig a b) :
    (p.add q).eval c A = p.eval c A + q.eval c A := rfl

/-- 構成D.7 の線形式の係数倍の評価。 -/
theorem Unary.eval_smul (r : k) (p : Unary k sig a b) :
    (Unary.smul r p).eval c A = c r • p.eval c A := rfl

end SHIGURE.Diagnostic.Spectral
