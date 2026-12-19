import Formal.SHIGURE.Part5.Transport.ConstraintTensorRestore

/-!
# 構成14.10c　多重線形性の条件を忘れる規則の置換

## Implementation notes

第8章の各生成規則を同じ名前とパラメータの規則に送り、子の位置も保つ。
図式の組み立てでは入力の型が表示に依存するため、各変数をその位置の型等式に沿って移す。
出力の候補を引用すると元の構文木が失われるので、各入力の評価から組み立ての評価を導く。
-/

open SHIGURE.ConstrainedChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (R : Type u) [CommRing R] [Algebra k R]

/-- 構成14.10c の組み立てで、入力型の移送と値の忘却は可換である。 -/
theorem drop_cast {s t : DiagramRuleType P} (h : s = t) (x : diagramRuleData (spec P) R s) :
    drop P t (cast (congrArg (diagramRuleData (spec P) R) h) x) =
      cast (congrArg (diagramRuleData P R) h) (drop P s x) := by
  cases h
  rfl

/-- 構成14.10c のテンソル表示から元の多項式規則への置換。頂点規則、スカラー、
図式の組み立てをそれぞれ元の開いた式に送る。 -/
def erase :
    RuleExpressionSubstitution (wholeDiagramRules (spec P) R) (wholeDiagramRules P R) where
  onType := id
  rule
    | .vertex v r, p =>
      OpenRuleExpr.app (R := wholeDiagramRules P R) (DiagramRule.vertex v r) p (fun j => .var j)
    | .scalar, p =>
      OpenRuleExpr.app (R := wholeDiagramRules P R) DiagramRule.scalar p (fun j => Fin.elim0 j)
    | .assemble, p =>
      OpenRuleExpr.app (R := wholeDiagramRules P R) DiagramRule.assemble p
        (fun j => takeVar _ j (assembly_type P ((diagramAssemblyEnumeration P).symm j)))

/-- 構成14.10c の図式の組み立ては、入力変数の評価と追加式の忘却により元の規則で評価できる。 -/
private theorem erase_assemble
    (p : PUnit.{u + 1})
    (y : (j : Fin (Nat.card (DiagramAssemblySlot (spec P)))) →
      diagramRuleData (spec P) R
        (diagramAssemblyType (spec P) ((diagramAssemblyEnumeration (spec P)).symm j)))
    (hy : DiagramAssemblyDefined (spec P) ((diagramAssemblyInputsEquiv (spec P) R).symm y)) :
    OpenRuleEvaluates (R := wholeDiagramRules P R)
      (Γ := fun i => diagramAssemblyType (spec P) ((diagramAssemblyEnumeration P).symm i))
      (fun j => drop P _ (y j)) ((erase P R).rule DiagramRule.assemble p)
      (Tensor.forget (P := P) (diagramAssemblyCandidate (spec P) _ hy)) := by
  let Γ := fun i => diagramAssemblyType (spec P) ((diagramAssemblyEnumeration P).symm i)
  let values := fun j => drop P (Γ j) (y j)
  let x := fun j => cast (congrArg (diagramRuleData P R)
    (assembly_type P ((diagramAssemblyEnumeration P).symm j))) (values j)
  obtain ⟨hx, he⟩ := assembly_forget P x y
    (fun j => drop_cast P R (assembly_type P ((diagramAssemblyEnumeration P).symm j)) (y j)) hy
  rw [he]
  exact OpenRuleEvaluates.app (R := wholeDiagramRules P R) (Γ := Γ) (inputs := values)
    DiagramRule.assemble p
    (fun j => takeVar _ j (assembly_type P ((diagramAssemblyEnumeration P).symm j))) x
    (fun j => takeVar_eval (wholeDiagramRules P R) (Γ := Γ) j
      (assembly_type P ((diagramAssemblyEnumeration P).symm j)) values) hx

/-- 構成14.10c の規則置換は、定義8.5 の各規則の適用域と評価を保つ。
頂点での次数検査を含む評価を入力から保ち、全体の組み立てで追加方程式を忘れる。 -/
theorem erase_sound : RuleExpressionSubstitutionSound (erase P R) (drop P) := by
  intro r p values defined
  cases r with
  | vertex v r =>
    exact (diagramVertexSubstitution_sound (R := R) P v) r p values defined
  | scalar =>
    exact OpenRuleEvaluates.app (R := wholeDiagramRules P R) DiagramRule.scalar p
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _)
  | assemble => exact erase_assemble P R p values defined

end SHIGURE.Transport.Constraint.Tensor
