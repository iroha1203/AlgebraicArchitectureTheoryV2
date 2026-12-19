import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialMap
import Formal.SHIGURE.Part5.Transport.MarkedProtocolReading

/-!
# 構成14.10b　次数と線形性を保つ許容規則

## Implementation notes

構成14.10b の恒等と合成を型付きの木に載せる。生成候補の比較には
全節の線形な比較を許し、許容判定には主成分の Law と保存式だけを使う。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution

variable (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u)

/-- 恒等と合成を持つ多項式方式の規則データ。 -/
def data : RuleData shape where
  Data _ := History d O P
  Parameter
    | .identity => Initial d O P
    | .composition => PUnit
  domain
    | .identity => Set.univ
    | .composition => {x | Fits (original (x.2 (0 : Fin 2))) (original (x.2 (1 : Fin 2)))}
  interpret
    | .identity,x => single x.val.1
    | .composition,x => join (x.val.2 (0 : Fin 2)) (x.val.2 (1 : Fin 2)) x.property

/-- 全ての節で線形な比較を用いる。 -/
instance records : Groupoid ((data d O P).Data shape.outputType) :=
  inferInstanceAs (Groupoid (History d O P))

/-- 生成候補間の比較は実際の記録の比較から取る。 -/
def presentation : RulePresentation (data d O P) :=
  ⟨RuleComparisonGraph.recordArrows _,fun _ _ f g => f = g⟩

/-- 規則で生成されない生記録でも同じ式で許容性を検査する。 -/
def rules : Rules (data d O P) (.atom shape.outputType) where
  Q _ := {x : History d O P | allowed (original x)}
  invariant f := Step.valid_iff (Tree.top f).val
  syntaxData := presentation d O P
  witness x := x

/-- 多項式方式で許容される全記録の亜群。 -/
abbrev Admitted := AdmissibleGroupoid (data d O P) (rules d O P).Q

/-- 主成分の比較を読む。 -/
def main : Admitted d O P ⥤ Part d O P :=
  (show ObjectProperty (History d O P) from (rules d O P).Q shape.outputType).ι ⋙ Tree.project _

variable {d O P}

/-- 主成分の許容性は実際の保存式を与える。 -/
theorem valid (x : Admitted d O P) : x.obj.main.val.Valid := x.property

/-- 恒等は許容される。 -/
theorem valid_single (s : Initial d O P) : allowed (original (single s)) :=
  allowed_unit s.val

/-- 許容記録は印の適合する合成で閉じる。 -/
theorem valid_join (x y : Admitted d O P) (h : Fits (original x.obj) (original y.obj)) :
    allowed (original (join x.obj y.obj h)) := by
  rw [original_join]
  exact allowed_compose h x.property y.property

end SHIGURE.Transport.Execution.Marked.Poly
