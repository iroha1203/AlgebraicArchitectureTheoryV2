import Formal.SHIGURE.Part5.Transport.MarkedProtocolFixed
import Formal.SHIGURE.Part5.Transport.MarkedProtocolSolutions

/-!
# 構成14.10b　固定部分を持つ解の輸送

## Implementation notes

同じ部分図式への同定を保持する解を、解族から部分図式を取る関手の
ファイバーで表示する。解の同定と固定部分の同定を別々に保持する。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Probe
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
variable (d : Probe O P) (p : EndpointChoice) (a : ModelGroupoid (Over O))
    {K : Type v'} [Category.{w'} K] (b : K ⥤ Paths U) (s : EndpointChoice) (Z : Over (b ⋙ paths j ⋙ O))

/-- 解から許容記録に戻る。 -/
def forget : d.Sol p a ⥤ Admitted O P :=
  CategoryTheory.Limits.CategoricalPullback.π₁ _ _ ⋙
    CategoryTheory.Limits.CategoricalPullback.π₁ _ _

/-- 固定部分図式の同定を追加した解。 -/
abbrev WithFixed (i : K ⥤ Paths V) (s : EndpointChoice) (Z : Over (i ⋙ O)) :=
  EndpointFiber (d.forget p a ⋙ diagram O P s i) Z

/-- 辺を忘れるときに、固定部分とその同定を持つ解も運ぶ。 -/
def fixedSolutions : d.WithFixed p a (b ⋙ paths j) s Z ⥤
    (d.keep j).WithFixed p ((select j O).core.obj a) b s Z :=
  endpointFiberMap (F := d.forget p a ⋙ diagram O P s (b ⋙ paths j))
    (F' := (d.keep j).forget p ((select j O).core.obj a) ⋙ diagram (paths j ⋙ O) P s b)
    (d.solutions j p a) (𝟭 _)
    (Functor.isoWhiskerLeft (d.forget p a) (diagramIso j b s O P)) Z Z (Iso.refl _)

/-- 元の解族関手の像がそのまま得られる。 -/
theorem fixed_solutions_obj (x : d.WithFixed p a (b ⋙ paths j) s Z) :
    ((d.fixedSolutions j p a b s Z).obj x).fst = (d.solutions j p a).obj x.fst := rfl

/-- 追加された同定の各成分を保つ。 -/
theorem fixed_solutions_app (x : d.WithFixed p a (b ⋙ paths j) s Z) (t : K) :
    ((d.fixedSolutions j p a b s Z).obj x).iso.hom.left.app t =
      ((diagramIso j b s O P).hom.app x.fst.fst.fst).left.app t ≫ x.iso.hom.left.app t :=
  congrArg (fun m => ((diagramIso j b s O P).hom.app x.fst.fst.fst).left.app t ≫ m)
    (Category.comp_id _)

/-- 固定の同定を保つ比較は、全ての節で元の制限と同じ作用。 -/
theorem fixed_solutions_map {x y : d.WithFixed p a (b ⋙ paths j) s Z} (f : x ⟶ y) :
    ((d.fixedSolutions j p a b s Z).map f).fst.fst.fst.hom =
      (restrict j O P).map f.fst.fst.fst.hom := rfl

/-- 解の固定同定も全ての観測を保つ。 -/
theorem solution_observation {i : K ⥤ Paths V} {Y : Over (i ⋙ O)}
    (x : d.WithFixed p a i s Y) (t : K) :
    x.iso.hom.left.app t ≫ Y.hom.app t = ((diagram O P s i).obj x.fst.fst.fst).hom.app t :=
  NatTrans.congr_app (Over.w x.iso.hom) t

end SHIGURE.Transport.Execution.Marked.Probe
