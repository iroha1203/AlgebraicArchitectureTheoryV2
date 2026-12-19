import Formal.SHIGURE.Part5.Transport.ProtocolBaseStep
import Formal.SHIGURE.Part5.Transport.MarkedProtocolClosure
import Formal.SHIGURE.Part5.Transport.MarkedProtocolRules

/-!
# 構成14.10b　恒等と合成の係数変更

## Implementation notes

中間図式の同一性に沿う状態の移動は関手の作用と可換する。
この事実で印の適合性と主要成分の合成を同時に運ぶ。
-/

open CategoryTheory
universe u v w m v' w' m' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)

/-- 恒等規則の図式と初期の印を移す。 -/
def initial (s : Start O P) : Start (O ⋙ F) Q :=
  ⟨(models F O).obj s.1,fun a => η.app _ (s.2 a)⟩

/-- 各頂点で恒等射は恒等射に移る。 -/
theorem unit_map (s : Start O P) :
    (raw F η O).obj (unit s) = unit (initial F η s) :=
  congrArg (fun h : ∀ a, F.obj (s.1.left.obj a) ⟶ F.obj (s.1.left.obj a) =>
    Tree.single (Step.mk (O := O ⋙ F) (P := Q) (State.underlying (initial F η s).1)
      (State.underlying (initial F η s).1)
      h (initial F η s).2)) (funext fun _ => F.map_id _)

/-- 中間図式の同一性から来る射の成分。 -/
theorem middle_map {A B : State O} (e : A = B) (a : Paths V) :
    F.map (middle e a) = middle (congrArg (states F O).obj e) a := by
  cases e
  exact F.map_id _

variable {x y : Raw O P}

/-- 係数変更が中間図式と印の適合性を保つ。 -/
theorem fits (h : Fits x y) : Fits ((raw F η O).obj x) ((raw F η O).obj y) := by
  refine ⟨congrArg (states F O).obj h.same,fun a => ?_⟩
  change Q.map (middle (congrArg (states F O).obj h.same) a)
    (Q.map (F.map (x.main.h a)) (η.app _ (x.main.mark a))) = η.app _ (y.main.mark a)
  rw [← middle_map,point F η (x.main.h a)]
  exact (point F η (middle h.same a) _).trans (congrArg (η.app _) (h.next a))

/-- 合成の主要成分と全ての補助記録は成分ごとの係数変更に移る。 -/
theorem compose_map (h : Fits x y) :
    (raw F η O).obj (compose x y h) =
      compose ((raw F η O).obj x) ((raw F η O).obj y) (fits F η h) := by
  refine (Tree.send_join (one F η O).obj x y (compose x y h).main).trans ?_
  refine congrArg (fun g : ∀ a, F.obj (x.main.src.left.obj a) ⟶ F.obj (y.main.dst.left.obj a) =>
    ((raw F η O).obj x).join ((raw F η O).obj y)
      (Step.mk (O := O ⋙ F) (P := Q) (send F η x.main).src (send F η y.main).dst g
        (send F η x.main).mark)) (funext fun a => ?_)
  change F.map (x.main.h a ≫ middle h.same a ≫ y.main.h a) =
    F.map (x.main.h a) ≫ middle (congrArg (states F O).obj h.same) a ≫ F.map (y.main.h a)
  rw [F.map_comp,F.map_comp,middle_map]

end SHIGURE.Transport.Execution.Marked.Change
