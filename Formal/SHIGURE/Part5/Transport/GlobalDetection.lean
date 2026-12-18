import Formal.SHIGURE.Part5.Transport.GlobalTests
import Formal.SHIGURE.Part5.Transport.GlobalExample

/-!
# 構成14.4　同じ値の射の異なるテストでの評価

## Implementation notes

一つの実現射から整数の量の二つの出力加群を読み、両方のテストで
元の射を評価する。指定テストだけを使うと恒等射と区別できない例で、
値の族に課した可換性と各テストでの可換性の差を検査する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 実際の整数モデルの二つの出力から選択した方の点を取る。 -/
def selectPoint (b : Bool) : ModuleCat.{0} ℤ × ModuleCat.{0} ℤ ⥤ Type :=
  (if b then CategoryTheory.Prod.snd _ _ else first) ⋙ CategoryTheory.forget _

/-- 二つのテストで同じ整数の値構造を備える。 -/
def paired : Tested Empty selectPoint where
  family := ⟨base.lang,fun _ => both.obj twin.obj⟩
  data _ := (Values.prescribed _).obj base
  agrees b := by cases b <;> rfl

/-- 第一成分は恒等、第二成分は零という一つの実現射の両テストでの表示。 -/
def partialZero : paired ⟶ paired where
  arrow := ⟨Vocabulary.identity _, fun _ => both.map hidden⟩
  read b := (Values.prescribed _).map (bases.map (if b then zero else 𝟙 index))
  square b := by
    cases b <;> refine ValueFamily.Hom.ext rfl fun s => heq_of_eq ?_ <;>
      funext x
    · exact (overId_apply (act 1) s x).symm
    · exact (overId_apply (act zero) s x).symm

/-- 指定テストでの一致だけでは元の射の可換式は成り立たない。 -/
theorem distinguish :
    (Tested.probe Empty selectPoint false).map partialZero = 𝟙 _ ∧
    partialZero ≫ 𝟙 paired ≠ 𝟙 paired ≫ 𝟙 paired := by
  constructor
  · apply CategoryTheory.Prod.hom_ext
    · exact (bases ⋙ Values.prescribed _).map_id index
    · funext i
      exact nomatch i
  · intro h
    rw [Category.comp_id,Category.id_comp] at h
    have w := congrArg (fun g : paired ⟶ paired => (g.arrow.map ()).2 (1 : ℤ)) h
    exact Int.one_ne_zero w.symm

end SHIGURE.Transport.Exact.Integer
