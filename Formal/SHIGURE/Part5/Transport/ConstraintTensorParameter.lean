import Formal.SHIGURE.Part5.Transport.ConstraintTensorInner
import Formal.SHIGURE.Part5.Transport.RestrictionParameter

/-!
# 構成14.10c　テンソル記録の規則パラメータの宣言制限

## Implementation notes

多重線形性の追加方程式は組立の適用域に現れ、原始規則のパラメータには現れない。
規則名は表示に依存し、出力を外すと規則の arity も変わるので、規則とパラメータの
組を元の表示と同定する。こうすれば外す出力の禁止係数まで残す制限計画を要求せず、
第8章と同じ変数の付け替えとスカラー零への置換を使える。
-/

open SHIGURE.ConstrainedChanges
open PolynomialSupportedTerminals PolynomialExpressionRules

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

open Restriction (Plan smaller retained)
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- 構成14.10c の追加方程式の前後で、規則とパラメータの組を相互に移す。 -/
def parameterEquiv (D : Input k) (R : Type u) [CommRing R] [Algebra k R] :
    (Σ r, (data (input D) R).Parameter r) ≃ (Σ r, (data D R).Parameter r) where
  toFun
    | ⟨.inl ⟨i, .vertex v a⟩, p⟩ => ⟨.inl ⟨i, .vertex v a⟩, p⟩
    | ⟨.inl ⟨i, .scalar⟩, p⟩ => ⟨.inl ⟨i, .scalar⟩, p⟩
    | ⟨.inl ⟨i, .assemble⟩, p⟩ => ⟨.inl ⟨i, .assemble⟩, p⟩
    | ⟨.inr i, p⟩ => ⟨.inr i, p⟩
  invFun
    | ⟨.inl ⟨i, .vertex v a⟩, p⟩ => ⟨.inl ⟨i, .vertex v a⟩, p⟩
    | ⟨.inl ⟨i, .scalar⟩, p⟩ => ⟨.inl ⟨i, .scalar⟩, p⟩
    | ⟨.inl ⟨i, .assemble⟩, p⟩ => ⟨.inl ⟨i, .assemble⟩, p⟩
    | ⟨.inr i, p⟩ => ⟨.inr i, p⟩
  left_inv := by rintro ⟨(⟨i, ⟨v, a⟩ | _ | _⟩ | i), p⟩ <;> rfl
  right_inv := by rintro ⟨(⟨i, ⟨v, a⟩ | _ | _⟩ | i), p⟩ <;> rfl

/-- 規則の適用可能性を仮定せず、全パラメータで係数変更を比較する。 -/
theorem parameterEquiv_change (D : Input k) (b : R →ₐ[k] S)
    (r : IndexedDiagramRule (input D).spec) (p : (data (input D) R).Parameter r) :
    parameterEquiv D S ⟨r, (change (input D) b).onParameter r p⟩ =
      ⟨(parameterEquiv D R ⟨r, p⟩).1, (change D b).onParameter
        (parameterEquiv D R ⟨r, p⟩).1 (parameterEquiv D R ⟨r, p⟩).2⟩ := by
  rcases r with ⟨i, ⟨v, a⟩ | _ | _⟩ | i <;> rfl

variable {D : Input k} (C : Plan D)

/-- 設定14.9(4) の宣言制限を、元の表示で選んだ任意の計画に沿って適用する。 -/
def param (r : IndexedDiagramRule (input D).spec) (p : (data (input D) R).Parameter r) :
    Σ a, (data (input (smaller C)) R).Parameter a :=
  let q := parameterEquiv D R ⟨r, p⟩
  (parameterEquiv (smaller C) R).symm (Restriction.param C q.1 q.2)

/-- 制限後の規則名とパラメータは第8章の多項式表示に戻しても一致する。 -/
theorem parameterEquiv_param (r : IndexedDiagramRule (input D).spec)
    (p : (data (input D) R).Parameter r) :
    parameterEquiv (smaller C) R (param C r p) =
      Restriction.param C (parameterEquiv D R ⟨r, p⟩).1 (parameterEquiv D R ⟨r, p⟩).2 :=
  (parameterEquiv (smaller C) R).apply_symm_apply _

/-- 設定14.9(4) の制限と係数変更の可換式。除外される出力も含む。 -/
theorem param_change (b : R →ₐ[k] S) (r : IndexedDiagramRule (input D).spec)
    (p : (data (input D) R).Parameter r) :
    param C r ((change (input D) b).onParameter r p) =
      ⟨(param C r p).1, (change (input (smaller C)) b).onParameter (param C r p).1 (param C r p).2⟩ := by
  apply (parameterEquiv (smaller C) S).injective
  rw [parameterEquiv_change, parameterEquiv_param, parameterEquiv_param, parameterEquiv_change]
  exact Restriction.param_change C b _ _

/-- 設定14.9(4) の生記録を出力型とする規則のパラメータでも両経路が一致する。 -/
theorem param_rawChange (b : R →ₐ[k] S) (r : IndexedDiagramRule (input D).spec)
    (p : (rawData (input D) R).Parameter r) :
    param C r ((rawChange (input D) b).onParameter r p) =
      ⟨(param C r p).1, (rawChange (input (smaller C)) b).onParameter
        (param C r p).1 (param C r p).2⟩ :=
  param_change C b r p

variable (i : D.Index) (v : (D.spec i).shape.Vertex)
    (s : PrimitiveOutputSlot ((D.spec i).signature v) ((D.spec i).rank v))
    (a : ArithmeticRule) (p : (arithmeticRules R
      (s.variables ((D.spec i).signature v) ((D.spec i).rank v))).Parameter a)

/-- 保持した算術規則では元の変数対応を用いた `retained` がパラメータとなる。 -/
theorem param_retained (h : ambientSlotKept (D.spec i) (C.atIndex i).names v s) :
    param (R := R) C (.inl ⟨i, .vertex v (.arithmetic s a)⟩) p =
      ⟨.inl ⟨i, .vertex v (.arithmetic
        (ambientSlotSelect (D.spec i) (C.atIndex i).names v s h) a)⟩,
        retained (R := R) (C.atIndex i) v s h a p⟩ := by
  classical
  have e : Restriction.selectParameter (R := R) (C.atIndex i) (.vertex v (.arithmetic s a)) p =
      ⟨.vertex v (.arithmetic (ambientSlotSelect (D.spec i) (C.atIndex i).names v s h) a),
        retained (R := R) (C.atIndex i) v s h a p⟩ := by
    simp only [Restriction.selectParameter, dif_pos h]
  exact congrArg (fun q : Σ r, diagramRuleParameter (C.atIndex i).spec R r =>
    (parameterEquiv (smaller C) R).symm ⟨.inl ⟨i, q.1⟩, q.2⟩) e

/-- 除外する算術規則では元の表示と同じスカラー零を用いる。 -/
theorem param_omitted (h : ¬ ambientSlotKept (D.spec i) (C.atIndex i).names v s) :
    param (R := R) C (.inl ⟨i, .vertex v (.arithmetic s a)⟩) p =
      ⟨.inl ⟨i, .scalar⟩, (0 : R)⟩ := by
  classical
  have e : Restriction.selectParameter (R := R) (C.atIndex i) (.vertex v (.arithmetic s a)) p =
      ⟨.scalar, (0 : R)⟩ := by
    simp only [Restriction.selectParameter, dif_neg h]
  exact congrArg (fun q : Σ r, diagramRuleParameter (C.atIndex i).spec R r =>
    (parameterEquiv (smaller C) R).symm ⟨.inl ⟨i, q.1⟩, q.2⟩) e

end SHIGURE.Transport.Constraint.Tensor
