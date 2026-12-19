import Formal.SHIGURE.Part5.Transport.CompleteEdges

/-!
# 系14.10a　指定された比較語の関係

## Implementation notes

関係の像を、指定された関係の各対を自由 groupoid の関手で
送ったものとして定義する。意味側の比較の等しさを関係の定義に使わない。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    (P : RulePresentation.{u,v,w,z} R)

/-- 各関係式を両辺とも同じ生成元の翻訳で書き換える。 -/
inductive ImageRelation :
    {x y : FreeRuleGroupoid (C.graph P.graph)} → (x ⟶ y) → (x ⟶ y) → Prop where
  /-- 元の指定された一対の像。 -/
  | image {x y : FreeRuleGroupoid P.graph} {f g : x ⟶ y} (h : P.relation f g) :
      ImageRelation ((C.edges P.graph).freeFunctor.map f)
        ((C.edges P.graph).freeFunctor.map g)

/-- 目標の構文表示。 -/
def syntaxData : RulePresentation C.target :=
  ⟨C.graph P.graph,fun _ _ f g => C.ImageRelation P f g⟩

/-- 関係式を課した後も比較語を運べる。 -/
theorem relations : PreservesRuleRelations P (C.syntaxData P) (C.edges P.graph) :=
  fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (ImageRelation.image (C := C) h)

/-- 元の指定関係が健全ならその像も健全である。 -/
theorem relations_sound (h : RelationsSound P) : RelationsSound (C.syntaxData P) := by
  intro x y f g e
  change C.ImageRelation P f g at e
  cases e with
  | @image x y f g hfg =>
    have nat := fun m : x ⟶ y =>
      freeEvaluation_transport (C.edges P.graph) C.arrows.raw (fun _ => rfl) (C.sound P.graph) m
    have a := nat f
    rw [h x y f g hfg,nat g] at a
    exact (cancel_epi _).mp a.symm

end Coordinates
end SHIGURE.Transport.Solution.Complete
