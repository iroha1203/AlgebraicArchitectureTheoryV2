import Formal.SHIGURE.Part5.Transport.MarkedProtocolEdges
import Formal.SHIGURE.Part5.Transport.MarkedProtocolInvariant

/-!
# 構成14.10b　印付き記録の reading

## Implementation notes

候補の評価の像とは独立に、根の状態写像の可換性で許容条件を判定する。
記録型自身を witness の型とするので、印と全節のデータがそのまま残る。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}

/-- 全記録上で許容性と witness を指定する。 -/
def rules (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    Rules (data O P) (.atom shape.outputType) where
  Q _ := {x : Raw O P | allowed x}
  invariant f := Step.valid_iff (Tree.top f)
  syntaxData := presentation O P
  witness x := x

variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)

/-- 成分を選ぶ操作は設定14.9(1) を満たす。 -/
def reading (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    Solution.Reading (rules O P) (rules (paths j ⋙ O) P) where
  θ := transport j O P
  preserves _ _ := allowed_restrict j
  witnesses _ := rfl
  comparisons := comparisons j O P
  generators := edges j O P
  relations := relations j O P
  sound := sound j O P

/-- 生記録の全比較を持つ許容記録の亜群。 -/
abbrev Admitted (O : Paths V ⥤ C) (P : C ⥤ Type m) :=
  AdmissibleGroupoid (data O P) (rules O P).Q

/-- 主要記録を取り出す。 -/
abbrev step (x : Admitted O P) : Step O P := Tree.main x.obj

/-- 各許容記録の主要記録は状態と観測の可換式を満たす。 -/
theorem valid (x : Admitted O P) : (step x).Valid := x.property

/-- 許容記録の間の比較を全て主要成分へ射影する。 -/
def main (O : Paths V ⥤ C) (P : C ⥤ Type m) : Admitted O P ⥤ Step O P :=
  (show ObjectProperty (Raw O P) from (rules O P).Q shape.outputType).ι ⋙ Tree.project _

/-- 許容記録の比較は主要成分で所定の比較を誘導する。 -/
theorem main_map {x y : Admitted O P} (f : x ⟶ y) :
    (main (paths j ⋙ O) P).map ((reading j O P).admitted.map f) =
      (steps j O P).map ((main O P).map f) := restrict_main j f.hom

end SHIGURE.Transport.Execution.Marked
