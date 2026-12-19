import Formal.SHIGURE.Part5.Transport.MarkedProtocolRules

/-!
# 構成14.10b　生成候補の比較の制限

## Implementation notes

各対の候補に対し、全ての記録の比較を生成元とする定義8.1 の表示を用いる。
候補の評価と記録の制限の可換式を両端に挿入することで、生成元の意味を保つ。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)

/-- 主要成分と全ての補助記録の比較を生成元として指定する。 -/
def presentation (O : Paths V ⥤ C) (P : C ⥤ Type m) : RulePresentation (data O P) :=
  ⟨RuleComparisonGraph.recordArrows _, fun _ _ f g => f = g⟩

/-- 実際の記録の制限が全比較に及ぼす作用。 -/
def comparisons (O : Paths V ⥤ C) (P : C ⥤ Type m) : Comparisons (transport j O P) where
  send e := (restrict j O P).map e
  identity := (restrict j O P).map_id
  composition := (restrict j O P).map_comp

/-- 候補の評価の両端に規則の輸送式を挿入する。 -/
def edges (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    RuleComparisonMap (transport j O P) (presentation O P).graph
      (presentation (paths j ⋙ O) P).graph where
  onGenerator {x y} e :=
    eqToHom ((transport j O P).eval_candidate x) ≫ (comparisons j O P).send e ≫
      eqToHom ((transport j O P).eval_candidate y).symm

/-- 規則評価の等式は生成元の意味付けで消える。 -/
theorem sound (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    GeneratorTransportSound (edges j O P) (comparisons j O P).raw (fun _ => rfl) := by
  intro x y e
  let a := (transport j O P).eval_candidate x
  let b := (transport j O P).eval_candidate y
  change (comparisons j O P).send e ≫ eqToHom b.symm =
    eqToHom a.symm ≫ eqToHom a ≫ (comparisons j O P).send e ≫ eqToHom b.symm
  simp

/-- 自由比較語で一致している関係を全て保つ。 -/
theorem relations (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    PreservesRuleRelations (presentation O P) (presentation (paths j ⋙ O) P) (edges j O P) :=
  fun _ _ _ _ h => congrArg _ (congrArg _ h)

end SHIGURE.Transport.Execution.Marked
