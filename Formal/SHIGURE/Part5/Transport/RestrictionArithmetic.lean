import Formal.SHIGURE.Part5.Transport.RestrictionParameter

/-!
# 構成14.10c　変数を一つの原始名で表したときの解釈

## Implementation notes

第8章の引用で選ぶ式の木は一意とは限らない。変数の付け替えは対応する変数を直接使い、
そのパラメータで演算した結果が、同じ置換の値写像になることを示す。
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

open MvPolynomial PolynomialExpressionRules PolynomialTermRuleTransport
variable {P : PolynomialDiagramSpec k} (C : Selection P)
  (v : P.shape.Vertex) (s : PrimitiveOutputSlot (P.signature v) (P.rank v))
  (h : ambientSlotKept P C.names v s)

local notation "Before" => s.variables (P.signature v) (P.rank v)
local notation "After" => PrimitiveOutputSlot.variables (C.spec.signature v) (C.spec.rank v)
  (ambientSlotSelect P C.names v s h)
local notation "shift" => MvPolynomial.rename (R := R) (Equiv.symm (ambientSlotVariables P C.names v s h))

omit [Algebra k R] in
/-- 定数・変数・二項演算の各パラメータが指定された多項式の制限を実現する。 -/
theorem retained_eval (a : ArithmeticRule) (p : (arithmeticRules R Before).Parameter a)
    (x : Fin (arithmeticShape.arity a) → MvPolynomial Before R) :
    shift ((arithmeticRules R Before).interpret a ⟨(p,x),Set.mem_univ _⟩) =
      (arithmeticRules R After).interpret a
        ⟨(retained C v s h a p,fun i => shift (x i)),Set.mem_univ _⟩ := by
  cases a with
  | constant => exact MvPolynomial.rename_C _ _
  | indeterminate => exact MvPolynomial.rename_X _ _
  | add => exact map_add shift _ _
  | multiply => exact map_mul shift _ _

/-- 保持された算術規則では、第8章の実際の置換木と直接の原始演算が同じ値を与える。 -/
theorem retained_tree (a : ArithmeticRule) (p : (arithmeticRules R Before).Parameter a)
    (x : Fin (arithmeticShape.arity a) → MvPolynomial Before R) :
    OpenRuleEvaluates (R := wholeDiagramRules C.spec R) (fun i => shift (x i))
      ((ambientArithmeticSubstitution (R := R) P C.names C.trees C.closed C.sorts C.totals
        C.quantities C.extra C.units v s h).rule a p)
      ((arithmeticRules R After).interpret a
        ⟨(retained C v s h a p,fun i => shift (x i)),Set.mem_univ _⟩) := by
  rw [← retained_eval]
  exact ambientArithmeticSubstitution_sound P C.names C.trees C.closed C.sorts C.totals
    C.quantities C.extra C.units v s h a p x (Set.mem_univ _)

end Restriction
end SHIGURE.Transport.Constraint
