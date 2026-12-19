import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialEndpoints
import Formal.SHIGURE.Part5.Transport.ProtocolBaseValues

/-!
# 構成14.10b　多項式方式の条件付き解族

## Implementation notes

各節の線形比較を共通の比較として読むと評価不変性が従う。
任意の印と全ての固定同定を含めて定理14.10を適用する。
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
variable (j : L ⥤q V) (f : Y ⟶ X) (η : P ⟶ pull f ⋙ Q)
    (d : Bounds V) (e : Probe O P) (r : ∀ i : e.J, Set (Q.obj ((pull f).obj (O.obj i.val))))
    (hr : ∀ i : e.J, Set.MapsTo (η.app (O.obj i.val)) (e.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Model d O))

/-- 印を状態射で移してから観測する一葉の評価。 -/
def formula : Solution.Formula (RecordEndpointFiber (meaning d O P) p a) e.Values :=
  .leaf {
    obj := fun x => Discrete.mk (e.measure (original x.fst.obj))
    map := fun h => eqToHom (congrArg Discrete.mk
      (e.invariant ((underlying d O P).map h.fst.hom))) }

/-- 二つの固定端での、線形な比較を用いた実際の条件付き解族。 -/
abbrev Sol := Solution.Fiber (formula d e p a) e.condition

/-- 残る位置での値は元の評価の射影。 -/
theorem respects : Solution.Formula.Respects
    ((reading j d O P).marked (selectModel j d O) (endpoints j d O P) p a)
    (formula d e p a) (formula (d.keep j) (e.keep j) p ((selectModel j d O).core.obj a))
    (e.project j) :=
  .leaf fun x => e.measure_keep j (original x.fst.obj)

/-- 構成14.10b の多項式方式での制限関手。 -/
def solutions : Sol d e p a ⥤ Sol (d.keep j) (e.keep j) p ((selectModel j d O).core.obj a) :=
  (reading j d O P).solutions (selectModel j d O) (endpoints j d O P) p a
    (respects j d e p a) (e.maps j)

/-- 係数変更後の評価を全ての位置で同じ印の写像により計算する。 -/
theorem base_respects : Solution.Formula.Respects
    ((baseReading f η d O).marked (pullModel f d O) (baseEndpoints f η d O) p a)
    (formula d e p a)
    (formula d (Change.target (pull f) Q e r) p ((pullModel f d O).core.obj a))
    (Change.values (pull f) η e r) :=
  .leaf fun x => Change.measure (pull f) η e r (original x.fst.obj)

/-- 各成分の値条件を保つ係数変更による解族関手。 -/
def baseSolutions :
    Sol d e p a ⥤ Sol d (Change.target (pull f) Q e r) p ((pullModel f d O).core.obj a) :=
  (baseReading f η d O).solutions (pullModel f d O) (baseEndpoints f η d O) p a
    (base_respects f η d e r p a) (Change.maps (pull f) η e r hr)

end SHIGURE.Transport.Execution.Marked.Poly
