import Formal.SHIGURE.Part5.Transport.CompleteInterchange
import Formal.SHIGURE.Part5.Transport.MixedPaths

/-!
# 系14.10a　混合変更の交換式

## Implementation notes

テンソル方式で解釈と係数が動く場合、命題14.6c の左随伴上の
標準同型を端点と中間同定に同時に挿入する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
open SHIGURE.Transport.Multilinear.Mixed SHIGURE.Transport.Composition

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {L : Type i} [CommRing L] {X Y Z D : Base L}
    (p : X ⟶ Y) (s : Y ⟶ D) (q : X ⟶ Z) (t : Z ⟶ D) (e : p ≫ s = q ≫ t)
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid (Base.Fiber X))

/-- 混合変更の標準比較に対する端点の交換式。 -/
theorem mixed :
    let U := (C.reading H Q hQ).admitted
    let F := Base.push p ⋙ Base.push s
    let G := Base.push q ⋙ Base.push t
    let δ := Base.squareIso p s q t e
    Composition.insert U F (C.square H Q hQ Φ F) δ =
      Functor.isoWhiskerLeft U (C.swap H Q hQ Φ δ) ≪≫ C.square H Q hQ Φ G :=
  C.square_swap H Q hQ Φ (Base.squareIso p s q t e)

/-- 混合変更の順序を交換しても合成に用いる中間の同定は同じ。 -/
theorem mixed_middle (x : Pair Φ) :
    let F := Base.push p ⋙ Base.push s
    C.middleMap H Q hQ Φ F (Base.squareIso p s q t e) x =
      C.middleMap H Q hQ Φ F (Iso.refl F) x :=
  C.middle_map H Q hQ Φ _ (Base.squareIso p s q t e) x

end Coordinates
end SHIGURE.Transport.Solution.Complete
