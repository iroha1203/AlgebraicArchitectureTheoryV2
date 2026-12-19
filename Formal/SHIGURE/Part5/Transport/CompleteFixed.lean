import Formal.SHIGURE.Part5.Transport.CompleteMeaning
import Formal.SHIGURE.Part5.Transport.SolutionFixed

/-!
# 系14.10a　完全な reading による固定図式の輸送

## Implementation notes

対応先の全許容記録で同定を指定するため、構成14.4 の逆対応で記録を読み、
元の同定の各成分に意味関手を適用する。順方向の像に限った同定では
目標の規則を記述できない。像での比較は端点比較と同じ往復同型から作り、
元の同定の自然性を使って設定14.9(2) の成分式を導く。
-/

open CategoryTheory CategoryTheory.Functor SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' b h
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Coordinates

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {A : Type i} [Category.{k} A] {B : Type i'} [Category.{k'} B]
    (F : A ⥤ B) {K : Type b} [Category.{h} K]
    (X : AdmissibleGroupoid R H.Q ⥤ (K ⥤ A))
    (d : K ⥤ A) (α : X ≅ (Functor.const _).obj d)

/-- 系14.10a の目標記録から取り出す図式。各頂点と各射に同じ意味関手を使う。 -/
def diagram : AdmissibleGroupoid C.target (C.rules H Q hQ).Q ⥤ (K ⥤ B) :=
  C.undo H Q hQ ⋙ X ⋙ (whiskeringRight K A B).obj F

/-- 設定14.9(2) の目標側の同定。逆対応で読み取った各記録の同定を運ぶ。 -/
def identification :
    C.diagram H Q hQ F X ≅ (Functor.const _).obj (d ⋙ F) :=
  isoWhiskerLeft (C.undo H Q hQ)
    (isoWhiskerRight α ((whiskeringRight K A B).obj F) ≪≫
      Functor.constComp _ d ((whiskeringRight K A B).obj F))

/-- 目標側の同定の各成分を任意の許容記録で計算する。 -/
theorem identification_hom_app (y : AdmissibleGroupoid C.target (C.rules H Q hQ).Q) (s : K) :
    ((C.identification H Q hQ F X d α).hom.app y).app s =
      F.map ((α.hom.app ((C.undo H Q hQ).obj y)).app s) :=
  Category.comp_id _

/-- 系14.10a の固定図式の比較。端点を運ぶ際の往復同型を各頂点で読む。 -/
def diagramIso :
    (C.reading H Q hQ).admitted ⋙ C.diagram H Q hQ F X ≅ X ⋙ (whiskeringRight K A B).obj F :=
  isoWhiskerRight (C.undoIso H Q hQ) (X ⋙ (whiskeringRight K A B).obj F)

/-- 設定14.9(2) の同定の成分式を元の記録の比較に対する自然性から得る。 -/
theorem fixed (c : AdmissibleGroupoid R H.Q) (s : K) :
    ((C.identification H Q hQ F X d α).hom.app ((C.reading H Q hQ).admitted.obj c)).app s =
      ((C.diagramIso H Q hQ F X).hom.app c).app s ≫ F.map ((α.hom.app c).app s) := by
  have n := NatTrans.congr_app (α.hom.naturality ((C.undoIso H Q hQ).hom.app c)) s
  rw [C.identification_hom_app]
  exact (congrArg (fun f => F.map f) (n.trans (Category.comp_id _)).symm).trans
    (F.map_comp _ _)

end SHIGURE.Transport.Solution.Complete.Coordinates
