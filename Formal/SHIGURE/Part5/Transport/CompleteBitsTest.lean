import Formal.SHIGURE.Part5.Transport.CompleteBits
import Formal.SHIGURE.Part5.Transport.CompleteEquivalence
import Formal.SHIGURE.Part5.Transport.SolutionReadingTest

/-!
# 系14.10a　二座標の制約付き解と指定関係

## Implementation notes

原始記録とその評価値をともに反転し、真を要求する評価条件を運ぶ。
同じ比較グラフで、指定関係を空にした場合との違いも検査する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
  SHIGURE.Transport.Solution.BitRules
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Bits

/-- 元の座標で真を要求する評価条件。 -/
def choose : Test Bool := .member flip id {true}

/-- 書き換えた条件だけが反転後の値を受け入れる。 -/
theorem choose_test : false ∈ (choose.move flip).holds ∧ false ∉ choose.holds :=
  ⟨(choose.move_iff flip true).mpr rfl,Bool.false_ne_true⟩

/-- 両端で同じ完全対応を用いて解族の同値を構成する。 -/
theorem equivalent (p : EndpointChoice) :
    (coord.solutions (rules id) (fun _ => .either positive (.neg positive))
      (fun _ => Set.ext fun _ => ⟨fun _ => Set.mem_univ _,fun _ => Classical.em _⟩)
      arrow CategoryTheory.Equivalence.refl p point (bit p) (Evaluation.standard _) flip choose).IsEquivalence :=
  coord.equivalent _ _ _ _ _ _ _ _ _ _ _

/-- 零項規則で生成した候補。 -/
def candidate : RuleCandidate data () :=
  ⟨.app () true (fun j => Fin.elim0 j), ⟨_,
    RuleEvaluates.app (R := data) () true
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _)⟩⟩

/-- 同じ生成元でも関係が与えられない場合。 -/
def empty : RulePresentation data :=
  ⟨(rules id).syntaxData.graph,fun _ _ _ _ => False⟩

/-- 恒等語の組が指定関係として運ばれるかは、元の指定に依存する。 -/
theorem relations :
    let x : FreeRuleGroupoid (rules id).syntaxData.graph := ⟨⟨candidate⟩⟩
    let f := (coord.edges (rules id).syntaxData.graph).freeFunctor.map (𝟙 x)
    coord.ImageRelation (rules id).syntaxData f f ∧ ¬ coord.ImageRelation empty f f := by
  intro x f
  refine ⟨Coordinates.ImageRelation.image (C := coord) (P := (rules id).syntaxData)
    (f := 𝟙 x) (g := 𝟙 x) rfl,?_⟩
  intro h
  have impossible {x y : FreeRuleGroupoid (coord.graph empty.graph)}
      {f g : x ⟶ y} (k : coord.ImageRelation empty f g) : False := by
    cases k with
    | image e => exact e
  exact impossible h

end SHIGURE.Transport.Solution.Complete.Bits
