import Formal.SHIGURE.Part5.Transport.CompleteComposition
import Formal.SHIGURE.Part5.Transport.ObservedInterchange

/-!
# 系14.10a　係数変更の順序と端点比較

## Implementation notes

変更順序の二経路を標準同型で結び、まず元の両端の比較に挿入する場合と、
目標の記録で変更順序を入れ替えてから端点比較を行う場合を照合する。
同じ標準同型が合成の中間にも用いられる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
open SHIGURE.Transport.Composition

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {A : Type i} [Category.{k} A] {B : Type i'} [Category.{k'} B]
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A)
    {F G : A ⥤ B} (δ : F ≅ G)

/-- 目標の許容記録における係数変更との交換。 -/
def swap : C.meaning H Q hQ Φ F ≅ C.meaning H Q hQ Φ G :=
  Functor.isoWhiskerLeft (C.undo H Q hQ ⋙ Φ) (mapChangesIso δ)

/-- 両端の比較と二経路の標準比較の交換式。 -/
theorem square_swap :
    Composition.insert (C.reading H Q hQ).admitted F (C.square H Q hQ Φ F) δ =
      Functor.isoWhiskerLeft (C.reading H Q hQ).admitted (C.swap H Q hQ Φ δ) ≪≫
        C.square H Q hQ Φ G := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  exact (mapChangesIso δ).hom.naturality (Φ.map ((C.undoIso H Q hQ).hom.app x))

universe b j bh jh ch m'
variable {U : Type b} [Category.{bh} U] {J : Type j} [Category.{jh} J]
    (T : CoefficientTheoryFamily.{b,j,bh,jh,ch,m'} U J)
    {a a' : U} (f : a ⟶ a') {P P' : J} (t : P ⟶ P')
    (Ψ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid (T.fiber a P'))

/-- 定理14.2 の交換同型で、記録の各端点から得られる同型は同じ。 -/
theorem coefficient :
    let L := (C.reading H Q hQ).admitted
    let F := T.theoryPullback a t ⋙ T.coefficientChange f P
    let G := T.coefficientChange f P' ⋙ T.theoryPullback a' t
    Composition.insert L F (C.square H Q hQ Ψ F) (T.interchange f t) =
      Functor.isoWhiskerLeft L (C.swap H Q hQ Ψ (T.interchange f t)) ≪≫ C.square H Q hQ Ψ G :=
  C.square_swap H Q hQ Ψ (T.interchange f t)

end Coordinates
end SHIGURE.Transport.Solution.Complete
