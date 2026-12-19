import Formal.SHIGURE.Part5.Transport.MarkedProtocolReading

/-!
# 構成14.10b　意味射の両端の比較

## Implementation notes

許容された主成分から図式間の自然変換を構成し、両端の同型の
正方形を射圏の同型にする。主成分の射影は全ての比較で制限と可換する。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}

/-- 許容記録が表す観測付き図式の実際の射。 -/
def meaning (O : Paths V ⥤ C) (P : C ⥤ Type m) : Admitted O P ⥤ ChangeGroupoid (Over O) where
  obj x := change _ ((step x).arrow (valid x))
  map {x y} f :=
    let a := (main O P).map f
    ⟨Arrow.isoMk (State.realizeIso a.left (valid x).src (valid y).src)
      (State.realizeIso a.right (valid x).dst (valid y).dst)
      (Step.arrow_comm a (valid x) (valid y)).symm⟩
  map_id x := by
    apply Core.hom_ext
    apply Arrow.hom_ext
    · apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext i
      exact congrArg (fun t : (main O P).obj x ⟶ (main O P).obj x => t.left.hom.app i)
        ((main O P).map_id x)
    · apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext i
      exact congrArg (fun t : (main O P).obj x ⟶ (main O P).obj x => t.right.hom.app i)
        ((main O P).map_id x)
  map_comp {x y z} f g := by
    apply Core.hom_ext
    apply Arrow.hom_ext
    · apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext i
      exact congrArg (fun t : (main O P).obj x ⟶ (main O P).obj z => t.left.hom.app i)
        ((main O P).map_comp f g)
    · apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext i
      exact congrArg (fun t : (main O P).obj x ⟶ (main O P).obj z => t.right.hom.app i)
        ((main O P).map_comp f g)

variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)

/-- 各端で恒等となる意味射の比較。 -/
def endpoints (O : Paths V ⥤ C) (P : C ⥤ Type m) :
    (reading j O P).admitted ⋙ meaning (paths j ⋙ O) P ≅
      meaning O P ⋙ mapChanges (select j O) :=
  NatIso.ofComponents (fun x => Iso.refl _) (by
    intro x y f
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    apply Core.hom_ext
    apply Arrow.hom_ext
    · apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext i
      exact congrArg (fun t : (steps j O P).obj (step x) ⟶
        (steps j O P).obj (step y) => t.left.hom.app i) (main_map j f)
    · apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext i
      exact congrArg (fun t : (steps j O P).obj (step x) ⟶
        (steps j O P).obj (step y) => t.right.hom.app i) (main_map j f))

end SHIGURE.Transport.Execution.Marked
