import Formal.SHIGURE.Part5.Transport.MarkedProtocolMeaning

/-!
# 構成14.10b　指定された部分図式との同定

## Implementation notes

解の端点とは独立に、部分図式を取る側を指定する。
同定を成分として持つ構成8.8 の引き戻しを使い、存在条件だけに落とさない。
制限した後に観測から状態を取り出すと、元の図式の同じ部分を得る。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
variable {K : Type v'} [Category.{w'} K] (b : K ⥤ Paths U) (p : EndpointChoice)

/-- 許容記録の一方の端から、選んだ状態図式を取り出す。 -/
def diagram (O : Paths V ⥤ C) (P : C ⥤ Type m) (p : EndpointChoice)
    (i : K ⥤ Paths V) : Admitted O P ⥤ (K ⥤ C) :=
  meaning O P ⋙ p.functor _ ⋙ Core.inclusion _ ⋙ Over.forget O ⋙
    (Functor.whiskeringLeft _ _ C).obj i

/-- 残した頂点の固定部分は、元の側と全ての射と比較において一致する。 -/
def diagramIso (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    (reading j O P).admitted ⋙ diagram (paths j ⋙ O) P p b ≅
      diagram O P p (b ⋙ paths j) ⋙ 𝟭 _ :=
  NatIso.ofComponents (fun x => by cases p <;> exact Iso.refl _) (by
    intro x y f
    cases p
    · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      apply NatTrans.ext
      exact funext fun i => congrArg (fun t : (steps j O P).obj (step x) ⟶
        (steps j O P).obj (step y) => t.left.hom.left.app (b.obj i)) (main_map j f)
    · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      apply NatTrans.ext
      exact funext fun i => congrArg (fun t : (steps j O P).obj (step x) ⟶
        (steps j O P).obj (step y) => t.right.hom.left.app (b.obj i)) (main_map j f))

/-- 許容記録に固定対象との同定を加えたもの。 -/
abbrev Fixed (O : Paths V ⥤ C) (P : C ⥤ Type m)
    (p : EndpointChoice) (i : K ⥤ Paths V) (d : K ⥤ C) := EndpointFiber (diagram O P p i) d

/-- 任意に選んだ部分図式の同定を保持する関手。 -/
def fixed (O : Paths V ⥤ C) (P : C ⥤ Type m) (d : K ⥤ C) :
    Fixed O P p (b ⋙ paths j) d ⥤ Fixed (paths j ⋙ O) P p b d :=
  endpointFiberMap (reading j O P).admitted (𝟭 _) (diagramIso j b p O P) d d (Iso.refl _)

/-- 運ばれた固定同定の各頂点での計算。 -/
theorem fixed_app (d : K ⥤ C) (x : Fixed O P p (b ⋙ paths j) d) (a : K) :
    (((fixed j b p O P d).obj x).iso.hom).app a =
      ((diagramIso j b p O P).hom.app x.fst).app a ≫ x.iso.hom.app a :=
  congrArg (fun m => ((diagramIso j b p O P).hom.app x.fst).app a ≫ m)
    (Category.comp_id _)

end SHIGURE.Transport.Execution.Marked
