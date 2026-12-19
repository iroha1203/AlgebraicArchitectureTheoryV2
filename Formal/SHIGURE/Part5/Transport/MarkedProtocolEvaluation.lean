import Formal.SHIGURE.Part5.Transport.MarkedProtocolMeaning
import Formal.SHIGURE.Part5.Transport.MarkedProtocolClosure

/-!
# 構成14.10b　固定端の有無によらない観測値の組

## Implementation notes

指定された頂点の積を一つの値対象とし、各成分で独立に比較不変性を
確かめる。式は一個の組を読む一葉で済む。有限の指定や空の指定を含む。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}

/-- 測定する頂点と、各頂点で許容する値。 -/
structure Probe (O : Paths V ⥤ C) (P : C ⥤ Type m) where
  /-- 観測の添字集合。 -/
  J : Set (Paths V)
  /-- 各観測に課す部分集合。 -/
  region : ∀ a : J, Set (P.obj (O.obj a.val))

namespace Probe
variable (d : Probe O P)

/-- 固定した観測対象の値の積。 -/
abbrev Values := ∀ a : d.J, P.obj (O.obj a.val)

/-- 観測値の各成分が指定された部分集合に属すること。 -/
def condition : Set d.Values := {e | ∀ a, e a ∈ d.region a}

/-- 印の像を観測して得る値。 -/
def measure (x : Raw O P) : d.Values := fun a => x.main.value a.val

/-- 全ての節の比較に対して観測の組が変わらない。 -/
theorem invariant {x y : Raw O P} (f : x ⟶ y) : d.measure x = d.measure y :=
  funext fun a => Step.value_eq (Tree.top f) a.val

/-- 適合する印の二段階合成での両段との値の一致。 -/
theorem compose_value {x y : Raw O P} (h : Fits x y) (hy : allowed y) :
    d.measure (compose x y h) = d.measure x ∧ d.measure (compose x y h) = d.measure y :=
  ⟨funext fun a => value_compose_first h hy a.val,funext fun a => value_compose_second h a.val⟩

/-- 合成での評価条件の保存。 -/
theorem compose_mem {x y : Raw O P} (h : Fits x y) (hy : allowed y)
    (hx : d.measure x ∈ d.condition) : d.measure (compose x y h) ∈ d.condition := by
  rw [(d.compose_value h hy).1]
  exact hx

variable (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 固定同定付きの記録から観測の組を読み取る。 -/
def formula : Solution.Formula (RecordEndpointFiber (meaning O P) p a) d.Values :=
  .leaf {
    obj := fun x => Discrete.mk (d.measure x.fst.obj)
    map := fun f => eqToHom (congrArg Discrete.mk (d.invariant f.fst.hom)) }

end Probe
end SHIGURE.Transport.Execution.Marked
