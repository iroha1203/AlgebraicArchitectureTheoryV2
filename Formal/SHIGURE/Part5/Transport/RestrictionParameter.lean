import Formal.SHIGURE.Part5.Transport.RestrictionData

/-!
# 構成14.10c　規則パラメータの宣言制限

## Implementation notes

算術変数の置換は変数名で表示する。第8章の開いた置換木では同じ変数を表す閉式を用いる。
捨てる出力にはスカラー零を割り当てる。適用域の外にあるパラメータも含めて作用を比べる。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
namespace Restriction
variable [Algebra k R] [Algebra k S] [Algebra k U]

open PolynomialExpressionRules PolynomialTermRuleTransport
variable {P : PolynomialDiagramSpec k} (C : Selection P)

/-- 選択した算術出力に属する一つのパラメータ。 -/
def retained (v : P.shape.Vertex) (s : PrimitiveOutputSlot (P.signature v) (P.rank v))
    (h : ambientSlotKept P C.names v s) :
    (a : ArithmeticRule) → (arithmeticRules R (s.variables (P.signature v) (P.rank v))).Parameter a →
      (arithmeticRules R ((ambientSlotSelect P C.names v s h).variables
        (C.spec.signature v) (C.spec.rank v))).Parameter a
  | .constant,p => p
  | .indeterminate,p => (ambientSlotVariables P C.names v s h).symm p
  | .add,p => p
  | .multiply,p => p

/-- 出力を捨てるときは arity も変わるため、規則名をパラメータとともに記録する。 -/
def selectParameter (r : DiagramRule P) (p : diagramRuleParameter P R r) :
    Σ a, diagramRuleParameter C.spec R a := by
  classical
  match r with
  | .vertex v (.arithmetic s a) =>
    exact if h : ambientSlotKept P C.names v s then
      ⟨.vertex v (.arithmetic (ambientSlotSelect P C.names v s h) a), retained C v s h a p⟩
      else ⟨.scalar,(0 : R)⟩
  | .vertex v .assemble => exact ⟨.vertex v .assemble,p⟩
  | .scalar => exact ⟨.scalar,p⟩
  | .assemble => exact ⟨.assemble,p⟩

/-- 規則名を伴うパラメータの係数変更。 -/
def parameterMap (P : PolynomialDiagramSpec k) (b : R →ₐ[k] S)
    (p : Σ r, diagramRuleParameter P R r) : Σ r, diagramRuleParameter P S r :=
  ⟨p.1, (wholeDiagramCoefficientRuleMap (P := P) b).onParameter p.1 p.2⟩

/-- 選んだ規則名とパラメータは係数変更と交換する。 -/
theorem selectParameter_change (b : R →ₐ[k] S) (r : DiagramRule P) (p : diagramRuleParameter P R r) :
    selectParameter C r ((wholeDiagramCoefficientRuleMap (P := P) b).onParameter r p) =
      parameterMap C.spec b (selectParameter C r p) := by
  classical
  rcases r with ⟨v,⟨s,a⟩ | _⟩ | _ | _
  · by_cases h : ambientSlotKept P C.names v s
    · simp only [selectParameter,dif_pos h]
      cases a <;> rfl
    · simp only [selectParameter,dif_neg h]
      exact congrArg (fun x : S => (⟨.scalar,x⟩ : Σ a, diagramRuleParameter C.spec S a))
        (map_zero b).symm
  all_goals rfl


variable {D : Input k} (F : Plan D)

/-- 元の翻訳添字でパラメータを制限する。最後の添字付けはそのまま残す。 -/
def param (r : IndexedDiagramRule D.spec) (p : (data D R).Parameter r) :
    Σ a, (data (smaller F) R).Parameter a := by
  match r with
  | .inl ⟨i,r⟩ =>
    let q := selectParameter (R := R) (F.atIndex i) r p
    exact ⟨Sum.inl ⟨i,q.1⟩,q.2⟩
  | .inr i => exact ⟨Sum.inr i,p⟩

/-- 設定14.9(4) のパラメータに関する第一の可換式。 -/
theorem param_change (b : R →ₐ[k] S) (r : IndexedDiagramRule D.spec)
    (p : (data D R).Parameter r) :
    param F r ((change D b).onParameter r p) =
      ⟨(param F r p).1,(change (smaller F) b).onParameter (param F r p).1 (param F r p).2⟩ := by
  rcases r with ⟨i,r⟩ | i
  · exact congrArg (fun q : Σ a, diagramRuleParameter (F.atIndex i).spec S a =>
      (⟨Sum.inl ⟨i,q.1⟩,q.2⟩ : Σ a, (data (smaller F) S).Parameter a))
      (selectParameter_change (F.atIndex i) b r p)
  · rfl

/-- 生記録を出力する表示でも同じ規則と同じパラメータが得られる。 -/
theorem param_rawChange (b : R →ₐ[k] S) (r : IndexedDiagramRule D.spec)
    (p : (rawData D R).Parameter r) :
    param F r ((rawChange D b).onParameter r p) =
      ⟨(param F r p).1,(rawChange (smaller F) b).onParameter (param F r p).1 (param F r p).2⟩ :=
  param_change F b r p

end Restriction
end SHIGURE.Transport.Constraint
