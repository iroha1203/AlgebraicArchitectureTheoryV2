import Formal.SHIGURE.Part5.Transport.RestrictionCandidate

/-!
# 構成14.10c　宣言制限と算術出力の係数変更

## Implementation notes

制限後も残る出力は変数の付け替え、除かれる出力はスカラーの零となる。
依存型の添字に沿う移送はそのまま保持し、値だけを計算する。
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

/-- 制限する前の頂点記録を、係数代数と宣言の両方で動かす。 -/
theorem record_change (v : P.shape.Vertex) (b : R →ₐ[k] S)
    (x : CoefficientStructure R (P.signature v) (P.rank v)) :
    ambientRecordValue P C.names v (x.map b.toRingHom) =
      (ambientRecordValue P C.names v x).map b.toRingHom := by
  change ((x.map b.toRingHom).toNatural.restrict (Selected.names (C.names v))).coefficients = _
  rw [CoefficientStructure.toNatural_map]
  exact NaturalStructure.coefficients_restrict_baseChange _ _ _

/-- 制限する規則の型。 -/
abbrev typ := diagramContextRuleType P C.names C.trees C.closed C.sorts C.totals C.quantities C.extra C.units

/-- 一つの翻訳での宣言制限の値写像。 -/
abbrev restrictData := diagramContextRuleData (R := R) P C.names C.trees C.closed C.sorts C.totals C.quantities C.extra C.units

/-- 宣言の添字が等しいとき、添字を移してから係数を変えても同じ値を得る。 -/
private theorem cast_map {i j : DiagramRuleType P} (e : i = j)
    (b : R →ₐ[k] S) (x : diagramRuleData P R i) (y : diagramRuleData P S i)
    (h : y = wholeDiagramCoefficientData b i x) :
    cast (congrArg (diagramRuleData P S) e) y =
      wholeDiagramCoefficientData (P := P) b j (cast (congrArg (diagramRuleData P R) e) x) := by
  subst j
  exact h

/-- 一つの算術出力で、宣言制限による変数変更は係数の写像と交換する。 -/
theorem slot_change (v : P.shape.Vertex) (s : PrimitiveOutputSlot (P.signature v) (P.rank v))
    (b : R →ₐ[k] S) (x : diagramRuleData P R (some (.inl ⟨v,some s⟩))) :
    restrictData C (some (.inl ⟨v,some s⟩))
        (wholeDiagramCoefficientData (P := P) b (some (.inl ⟨v,some s⟩)) x) =
      wholeDiagramCoefficientData (P := C.spec) b (typ C (some (.inl ⟨v,some s⟩)))
        (restrictData C (some (.inl ⟨v,some s⟩)) x) := by
  classical
  by_cases h : ambientSlotKept P C.names v s
  · have e : (some (.inl ⟨v,some (ambientSlotSelect P C.names v s h)⟩) :
        DiagramRuleType C.spec) = typ C (some (.inl ⟨v,some s⟩)) := by
      simp only [typ,diagramContextRuleType,dif_pos h]
    have a := cast_map e b (MvPolynomial.rename (ambientSlotVariables P C.names v s h).symm x)
      _ (MvPolynomial.map_rename b.toRingHom (ambientSlotVariables P C.names v s h).symm x).symm
    simpa only [restrictData,diagramContextRuleData,dif_pos h,eq_mpr_eq_cast] using a
  · have e : (some (.inr PUnit.unit) : DiagramRuleType C.spec) =
        typ C (some (.inl ⟨v,some s⟩)) := by
      simp only [typ,diagramContextRuleType,dif_neg h]
    have a := cast_map e b (0 : R) (0 : S) (map_zero b).symm
    simpa only [restrictData,diagramContextRuleData,dif_neg h,eq_mpr_eq_cast] using a

end Restriction
end SHIGURE.Transport.Constraint
