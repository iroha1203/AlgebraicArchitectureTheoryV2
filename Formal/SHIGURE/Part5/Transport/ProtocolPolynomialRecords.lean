import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPart
import Formal.SHIGURE.Part5.Transport.ProtocolBaseJoin
import Formal.SHIGURE.Part5.Transport.MarkedProtocolClosure

/-!
# 構成14.10b　型を保つ恒等記録と合成規則

## Implementation notes

全ての節で線形写像と原始操作の型を保つ。中間の同一性を取り除くと
中間図式を同定する射は恒等となり、合成の線形性が従う。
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
variable {d : Bounds V}

/-- 各節の比較は両方向とも線形。 -/
abbrev History (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) :=
  Tree (Part d O P)

/-- 生の記録と全比較への忠実な忘却。 -/
def underlying (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) :
    History d O P ⥤ Raw O P :=
  Tree.map (Part.forget d O P)

/-- 共通計算で型の条件だけを忘れる。 -/
abbrev original (x : History d O P) := (underlying d O P).obj x

/-- 木の形と各節の実際の一段から記録の等号が得られる。 -/
theorem original_injective : Function.Injective (original (d := d) (O := O) (P := P)) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  change Tree.mk s (fun i => (x i).val) = Tree.mk t (fun i => (y i).val) at h
  obtain ⟨rfl,h⟩ := Tree.mk.inj h
  exact congrArg (Tree.mk s) (funext fun i => Part.ext (congrFun (eq_of_heq h) i))

/-- 恒等記録の初期値は次数指定を満たす任意の図式と印。 -/
abbrev Initial (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) :=
  {s : Start O P // Within d (State.underlying s.1)}

/-- 恒等規則。 -/
def single (s : Initial d O P) : History d O P :=
  Tree.single ⟨(unit s.val).main,s.property,s.property,fun _ => (linearMaps X).id_mem _⟩

/-- 同一の状態の間の標準同定は線形。 -/
theorem middle_linear {A B : State O} (e : A = B) (a : Paths V) :
    linearMaps X (middle e a) := by
  cases e
  exact (linearMaps X).id_mem _

/-- 合成は中間状態と印を検査し、両段の記録を保持する。 -/
def join (x y : History d O P) (h : Fits (original x) (original y)) : History d O P :=
  x.join y ⟨(compose _ _ h).main,x.main.typed.src,y.main.typed.dst,fun a =>
    (linearMaps X).comp_mem _ _ (x.main.typed.state a)
      ((linearMaps X).comp_mem _ _ (middle_linear h.same a) (y.main.typed.state a))⟩

/-- 各節の型を忘れても合成の主要成分と補助記録は同じ。 -/
theorem original_join (x y : History d O P) (h : Fits (original x) (original y)) :
    original (join x y h) = compose _ _ h :=
  Tree.send_join (Part.forget d O P).obj x y _

end SHIGURE.Transport.Execution.Marked.Poly
