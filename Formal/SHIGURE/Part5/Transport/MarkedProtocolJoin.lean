import Formal.SHIGURE.Part5.Transport.MarkedProtocolKeep

/-!
# 構成14.10b　中間図式と印を検査する合成

## Implementation notes

中間図式の等式による状態の移動を明示する。印の一致はこの移動を
含めて要求する。合成した記録には主成分と別に両段階の全記録が残る。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}

/-- 恒等記録に指定する図式と印。 -/
abbrev Start (O : Paths V ⥤ C) (P : C ⥤ Type m) :=
  Σ X : Over O, ∀ a, P.obj (X.left.obj a)

/-- 指定した図式と印を持つ恒等記録。 -/
def unit (s : Start O P) : Raw O P :=
  Tree.single ⟨State.underlying s.1,State.underlying s.1,fun _ => 𝟙 _,s.2⟩

/-- 中間図式の等式を各頂点で状態の同定として読む。 -/
def middle {A B : State O} (h : A = B) (a : Paths V) : A.left.obj a ⟶ B.left.obj a :=
  eqToHom (congrArg (fun Z : State O => Z.left.obj a) h)

/-- 二段の合成規則の適用域。 -/
structure Fits (x y : Raw O P) : Prop where
  /-- 中間図式の同一性。 -/
  same : x.main.dst = y.main.src
  /-- 次の印が最初の印の像である。 -/
  next (a) : P.map (middle same a) (P.map (x.main.h a) (x.main.mark a)) = y.main.mark a

/-- 中間の同一性に沿って二つの状態写像を合成する。 -/
def compose (x y : Raw O P) (h : Fits x y) : Raw O P :=
  x.join y ⟨x.main.src,y.main.dst,fun a => x.main.h a ≫ middle h.same a ≫ y.main.h a,x.main.mark⟩

variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)

/-- 残した頂点で同じ印を取る。 -/
def start (s : Start O P) : Start (paths j ⋙ O) P :=
  ⟨(select j O).obj s.1,fun a => s.2 ((paths j).obj a)⟩

/-- 成分抽出は恒等記録を保つ。 -/
theorem unit_restrict (s : Start O P) : (restrict j O P).obj (unit s) = unit (start j s) := rfl

/-- 中間同一性と印の適合性は制限先で保たれる。 -/
theorem Fits.keep {x y : Raw O P} (h : Fits x y) :
    Fits ((restrict j O P).obj x) ((restrict j O P).obj y) :=
  ⟨congrArg (State.pull (paths j) O).obj h.same,fun a => h.next ((paths j).obj a)⟩

/-- 成分抽出は主成分と補助証人の全てにわたって合成を保つ。 -/
theorem compose_restrict (x y : Raw O P) (h : Fits x y) :
    (restrict j O P).obj (compose x y h) =
      compose ((restrict j O P).obj x) ((restrict j O P).obj y) (h.keep j) :=
  Tree.send_join (steps j O P).obj x y _

end SHIGURE.Transport.Execution.Marked
