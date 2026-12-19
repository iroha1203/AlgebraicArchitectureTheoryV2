import Formal.SHIGURE.Part5.Transport.MarkedProtocolTwice
import Formal.SHIGURE.Part5.Transport.MarkedProtocolFixedSolutions

/-!
# 構成14.10b　解の同定と二段階の制限

## Implementation notes

固定側の選択を明示して端点比較の恒等射を消去する。
制限を二度行うとき、添字の経路関手に依存する型を異種等式で比較する。
-/

open CategoryTheory
universe u v w m v' w'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Probe
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)
variable {W : Type u} [Quiver.{u} W] (k : W ⥤q U)
variable (d : Probe O P) (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 始域・終域のどちらを固定しても同定は元の図式の同定の制限となる。 -/
theorem solutions_identification (x : d.Sol p a) :
    HEq ((d.solutions j p a).obj x).fst.iso.hom.iso.hom
      ((select j O).map x.fst.iso.hom.iso.hom) := by
  cases p <;> exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- 二段の辺忘却が送る端点同定は直接の制限に一致する。 -/
theorem identification_comp (x : d.Sol p a) :
    HEq (((d.keep j).solutions k p ((select j O).core.obj a)).obj
      ((d.solutions j p a).obj x)).fst.iso.hom.iso.hom
      ((d.solutions (k ⋙q j) p a).obj x).fst.iso.hom.iso.hom := by
  refine HEq.trans ((d.keep j).solutions_identification k p _ _) ?_
  refine HEq.trans ?_ (d.solutions_identification (k ⋙q j) p a x).symm
  cases p <;> apply HEq.trans (heq_of_eq (congrArg (select k (paths j ⋙ O)).map
    (eq_of_heq (d.solutions_identification j _ a x)))) <;>
    change HEq ((along (paths k ⋙ paths j) O).map x.fst.iso.hom.iso.hom)
      ((along (paths (k ⋙q j)) O).map x.fst.iso.hom.iso.hom) <;> rw [paths_comp]

/-- 固定部分の同定の各成分は変化しない。 -/
theorem fixed_identification {K : Type v'} [Category.{w'} K]
    (b : K ⥤ Paths U) (s : EndpointChoice) (Z : Over (b ⋙ paths j ⋙ O))
    (x : d.WithFixed p a (b ⋙ paths j) s Z) (t : K) :
    HEq (((d.fixedSolutions j p a b s Z).obj x).iso.hom.left.app t) (x.iso.hom.left.app t) := by
  rw [fixed_solutions_app]
  cases s <;> exact heq_of_eq (Category.id_comp _)

end SHIGURE.Transport.Execution.Marked.Probe
