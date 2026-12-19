import Formal.SHIGURE.Part5.Transport.MarkedProtocolJoin
import Formal.SHIGURE.Part5.Transport.SolutionReading

/-!
# 構成14.10b　定義8.1 の規則とその制限

## Implementation notes

記録型は一つとし、恒等を零項、合成を二項の規則記号とする。
前者のパラメータが始域の図式と印を保持する。後者には余分な
パラメータを付けず、中間の図式と印の条件を適用域に用いる。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
open SHIGURE.ConstrainedChanges
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}

/-- 恒等と合成の二記号。 -/
inductive Symbol where
  /-- 印付きの恒等。 -/
  | identity
  /-- 印の一致を伴う合成。 -/
  | composition

/-- 一種類の生記録を用いる定義8.1 の規則記号。 -/
def shape : RuleShape where
  TypeName := Unit
  outputType := ()
  Rule := Symbol
  arity
    | .identity => 0
    | .composition => 2
  inputType _ _ := ()
  resultType _ := ()

/-- 定義8.1 の恒等記録と二段階の合成。 -/
def data (O : Paths V ⥤ C) (P : C ⥤ Type m) : RuleData shape where
  Data _ := Raw O P
  Parameter
    | .identity => Start O P
    | .composition => PUnit
  domain
    | .identity => Set.univ
    | .composition => {x | Fits (x.2 (0 : Fin 2)) (x.2 (1 : Fin 2))}
  interpret
    | .identity,x => unit x.val.1
    | .composition,x => compose (x.val.2 (0 : Fin 2)) (x.val.2 (1 : Fin 2)) x.property

/-- 出力型の比較を全ての節の同型で与える。 -/
instance records (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    Groupoid ((data O P).Data shape.outputType) :=
  inferInstanceAs (Groupoid (Raw O P))

variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)

/-- 残る成分を取り出す規則の写像。 -/
def transport (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    RuleMap (data O P) (data (paths j ⋙ O) P) where
  onData _ := (restrict j O P).obj
  onParameter
    | .identity => start j
    | .composition => id
  domain_mem
    | .identity,_ => Set.mem_univ _
    | .composition,x => Fits.keep j x.property
  interpret_comm
    | .identity,x => unit_restrict j x.val.1
    | .composition,x => compose_restrict j _ _ x.property

end SHIGURE.Transport.Execution.Marked
