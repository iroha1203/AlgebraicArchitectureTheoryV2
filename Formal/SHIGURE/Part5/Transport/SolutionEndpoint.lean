import Formal.SHIGURE.Part5.Transport.SolutionAdmissible
import Formal.SHIGURE.Part5.Transport.SolutionFiberEquivalence

/-!
# 設定14.9(2) と定理14.10　意味射の両端と同定

## Implementation notes

第7章の変更 groupoid の比較を与えることで二つの端点比較と意味射の
可換正方形を同時に指定する。構成8.8 の端点の選択により共通の式を得る。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]
    {W : Witness S} {H : Rules.{u,v,w,z} R W} {H' : Rules.{u,v,w,z} R' W}
    (r : Reading H H')
    {A : Type i} [Category.{k} A] {A' : Type i'} [Category.{k'} A']
    {Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A}
    {Φ' : AdmissibleGroupoid R' H'.Q ⥤ ChangeGroupoid A'} (F : A ⥤ A')
    (κ : r.admitted ⋙ Φ' ≅ Φ ⋙ mapChanges F)

namespace Reading

/-- 始域・終域の比較を意味射の比較の各辺から取り出す。 -/
def endpoint (p : EndpointChoice) :
    r.admitted ⋙ (Φ' ⋙ p.functor A') ≅ (Φ ⋙ p.functor A) ⋙ F.core := by
  cases p
  · exact Functor.isoWhiskerRight κ (source A')
  · exact Functor.isoWhiskerRight κ (target A')

/-- 両端の比較は同じ意味射の可換正方形を構成する。 -/
theorem square (c : AdmissibleGroupoid R H.Q) :
    ((r.endpoint F κ .source).hom.app c).iso.hom ≫ F.map (Φ.obj c).of.hom =
      (Φ'.obj (r.admitted.obj c)).of.hom ≫ ((r.endpoint F κ .target).hom.app c).iso.hom :=
  (κ.hom.app c).iso.hom.w

variable (p : EndpointChoice) (a : ModelGroupoid A)

/-- 許容記録と端点同定を組にした構成8.8 の第一の引き戻しへの作用。 -/
abbrev marked : RecordEndpointFiber Φ p a ⥤ RecordEndpointFiber Φ' p (F.core.obj a) :=
  endpointFiberMap r.admitted F.core (r.endpoint F κ p) a _ (Iso.refl _)

/-- 端点同定の新しい値は比較に元の同定の像を続けたもの。 -/
theorem marked_iso (x : RecordEndpointFiber Φ p a) :
    ((r.marked F κ p a).obj x).iso = (r.endpoint F κ p).app x.fst ≪≫ F.core.mapIso x.iso := by
  apply Iso.ext
  change _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

/-- 評価が同定を読むときにも使える、同定を明示した対象への作用。 -/
theorem marked_obj (x : RecordEndpointFiber Φ p a) :
    (r.marked F κ p a).obj x = endpointFiberObj _ _ (r.admitted.obj x.fst)
      ((r.endpoint F κ p).app x.fst ≪≫ F.core.mapIso x.iso) := by
  rw [← r.marked_iso F κ p a x]
  rfl

end Reading
end SHIGURE.Transport.Solution
