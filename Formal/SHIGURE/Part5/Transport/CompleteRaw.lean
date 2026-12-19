import Formal.SHIGURE.Part5.Transport.CompleteRestriction

/-!
# 系14.10a　制限と係数変更の比較射

## Implementation notes

縦の変更は一方の座標を戻してから他方の座標を適用する。
往復で生じる同定は等式による射なので、全ての比較の上で
可換正方形と合成の整合性が得られる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
variable {S : RuleShape.{u}} {A B D : RuleData.{u,v} S}
    [Groupoid.{w} (A.Data S.outputType)] [Groupoid.{w} (B.Data S.outputType)]
    [Groupoid.{w} (D.Data S.outputType)]
    (X : Coordinates A) (Y : Coordinates B) (Z : Coordinates D)
    (f : A.Data S.outputType ⥤ B.Data S.outputType)
    (g : B.Data S.outputType ⥤ D.Data S.outputType)

/-- 比較射も含む目標側の縦の変更。 -/
def verticalRaw : X.target.Data S.outputType ⥤ Y.target.Data S.outputType :=
  X.restore ⋙ f ⋙ Y.arrows.raw

/-- 往復は比較射上でも恒等である。 -/
theorem raw_back : X.arrows.raw ⋙ X.restore = 𝟭 _ :=
  Functor.ext_of_iso X.returnIso (X.back) (fun _ => rfl)

/-- 逆対応から始める往復でも比較射は元に戻る。 -/
theorem raw_forth : X.restore ⋙ X.arrows.raw = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => (X.t S.outputType).apply_symm_apply x) ?_
  intro x y f
  apply X.restore_injective
  simp only [Functor.map_comp,eqToHom_map]
  change eqToHom (X.back (X.restore.obj x)) ≫ X.restore.map f ≫
    eqToHom (X.back (X.restore.obj y)).symm = _
  rfl

/-- 一方で座標を先に変え、他方で縦の変更を先に行う正方形。 -/
theorem raw_square : f ⋙ Y.arrows.raw = X.arrows.raw ⋙ X.verticalRaw Y f := by
  change _ = (X.arrows.raw ⋙ X.restore) ⋙ f ⋙ Y.arrows.raw
  rw [X.raw_back]
  rfl

/-- 目標での恒等変更。 -/
theorem raw_id : X.verticalRaw X (𝟭 _) = 𝟭 _ := X.raw_forth

/-- 目標での二つの変更を合成すると中間の対応が消える。 -/
theorem raw_comp : X.verticalRaw Y f ⋙ Y.verticalRaw Z g = X.verticalRaw Z (f ⋙ g) := by
  change X.restore ⋙ f ⋙ (Y.arrows.raw ⋙ Y.restore) ⋙ g ⋙ Z.arrows.raw = _
  rw [Y.raw_back]
  rfl

end Coordinates
end SHIGURE.Transport.Solution.Complete
