import Formal.SHIGURE.Part5.Transport.ProtocolBaseRoutes

/-!
# 構成14.10b　観測付き固定部分図式の係数変更

## Implementation notes

固定する部分を選ぶ関手 `i` と、その部分を取る端 `s` は解の固定端 `p` と独立にする。
固定対象と同定はともに観測付きの `Over` で運ぶ。状態図式だけを後合成すると
同定が観測を保つ条件が抜けるため、構成8.8 のファイバーに `models` を作用させる。
-/

open CategoryTheory
universe u v w m v' w'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)
    {K : Type v'} [Category.{w'} K]

/-- 構成14.10b の部分図式を取る操作は係数変更と全ての比較射で可換。 -/
def diagramIso (O : Paths V ⥤ C) (i : K ⥤ Paths V) (s : EndpointChoice) :
    (reading F η O).admitted ⋙ diagram (O ⋙ F) Q s i ≅
      diagram O P s i ⋙ models F (i ⋙ O) :=
  NatIso.ofComponents (fun _ => by cases s <;> exact Iso.refl _) (by
    intro x y f
    cases s
    · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      apply Over.OverMorphism.ext
      apply NatTrans.ext
      exact funext fun t => congrArg (fun a : (one F η O).obj (step x) ⟶
        (one F η O).obj (step y) => a.left.hom.app (i.obj t)) (main_map F η f)
    · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      apply Over.OverMorphism.ext
      apply NatTrans.ext
      exact funext fun t => congrArg (fun a : (one F η O).obj (step x) ⟶
        (one F η O).obj (step y) => a.right.hom.app (i.obj t)) (main_map F η f))

/-- 構成14.10b で固定同定を持つ許容記録を、指定した観測ごと運ぶ。 -/
def fixed (O : Paths V ⥤ C) (i : K ⥤ Paths V) (s : EndpointChoice) (Z : Over (i ⋙ O)) :
    Fixed O P s i Z ⥤ Fixed (O ⋙ F) Q s i ((models F (i ⋙ O)).obj Z) :=
  endpointFiberMap (reading F η O).admitted (models F (i ⋙ O)) (diagramIso F η O i s)
    Z _ (Iso.refl _)

/-- `fixed` の固定同定における各成分は、元の同定の係数変更である。 -/
theorem fixed_app (O : Paths V ⥤ C) (i : K ⥤ Paths V) (s : EndpointChoice)
    (Z : Over (i ⋙ O)) (x : Fixed O P s i Z) (t : K) :
    HEq (((fixed F η O i s Z).obj x).iso.hom.left.app t) (F.map (x.iso.hom.left.app t)) := by
  cases s <;> exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- `fixed` の比較射への作用は補助記録の全ての節を含む。 -/
theorem fixed_map (O : Paths V ⥤ C) (i : K ⥤ Paths V) (s : EndpointChoice)
    (Z : Over (i ⋙ O)) {x y : Fixed O P s i Z} (f : x ⟶ y) :
    ((fixed F η O i s Z).map f).fst.hom = (raw F η O).map f.fst.hom := rfl

variable (d : Probe O P) (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo (η.app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))
    (i : K ⥤ Paths V) (s : EndpointChoice) (Z : Over (i ⋙ O))

/-- 構成14.10b の値条件の保存から、部分図式の固定同定を伴う解族を運ぶ。 -/
def fixedSolutions : d.WithFixed p a i s Z ⥤
    (target F Q d r).WithFixed p ((models F O).core.obj a) i s ((models F (i ⋙ O)).obj Z) :=
  endpointFiberMap (F := d.forget p a ⋙ diagram O P s i)
    (F' := (target F Q d r).forget p ((models F O).core.obj a) ⋙ diagram (O ⋙ F) Q s i)
    (solutions F η d r hr p a) (models F (i ⋙ O))
    (Functor.isoWhiskerLeft (d.forget p a) (diagramIso F η O i s)) Z _ (Iso.refl _)

/-- `fixedSolutions` は端点同定と評価値を含む元の解族関手に重なる。 -/
theorem fixed_solutions_obj (x : d.WithFixed p a i s Z) :
    ((fixedSolutions F η d r hr p a i s Z).obj x).fst =
      (solutions F η d r hr p a).obj x.fst := rfl

/-- `fixedSolutions` が運ぶ固定同定を、任意の指定頂点で計算する。 -/
theorem fixed_identification (x : d.WithFixed p a i s Z) (t : K) :
    HEq (((fixedSolutions F η d r hr p a i s Z).obj x).iso.hom.left.app t)
      (F.map (x.iso.hom.left.app t)) := by
  cases s <;> exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- `fixedSolutions` の同定は係数変更後の観測と可換する。 -/
theorem fixed_observation (x : d.WithFixed p a i s Z) (t : K) :
    ((fixedSolutions F η d r hr p a i s Z).obj x).iso.hom.left.app t ≫ F.map (Z.hom.app t) =
      ((diagram (O ⋙ F) Q s i).obj ((reading F η O).admitted.obj x.fst.fst.fst)).hom.app t :=
  NatTrans.congr_app (Over.w ((fixedSolutions F η d r hr p a i s Z).obj x).iso.hom) t

/-- `fixedSolutions` は固定同定と両立する比較射の各節に係数変更を施す。 -/
theorem fixed_solutions_map {x y : d.WithFixed p a i s Z} (f : x ⟶ y) :
    ((fixedSolutions F η d r hr p a i s Z).map f).fst.fst.fst.hom =
      (raw F η O).map f.fst.fst.fst.hom := rfl

end SHIGURE.Transport.Execution.Marked.Change
