import Formal.SHIGURE.Part5.Transport.MixedScalar
import Formal.SHIGURE.Part5.Transport.MixedWhisker

/-!
# 命題14.6c　三つの係数変更

## Implementation notes

第7章の比較を右随伴の一致に対応させることで、三つの代数射の結合則による
輸送を含めた等式を得る。恒等射の合成に対する輸送にも同じ方法を使う。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] (P : SemanticChanges.TensorTheory.Presentation k)
  (p : SingleOutput P) {A B C D : CommAlgCat.{u} k} (b : A ⟶ B)

include p

/-- 三つの係数変更を合成する二つの経路の一致。 -/
theorem scalar_assoc (c : B ⟶ C) (d : C ⟶ D) :
    Functor.isoWhiskerRight (modelScalarTower P b c) (coefficientChange P d) ≪≫
      modelScalarTower P (b ≫ c) d ≪≫ eqToIso (congrArg (coefficientChange P) (Category.assoc b c d)) =
    Functor.associator (coefficientChange P b) (coefficientChange P c) (coefficientChange P d) ≪≫
      Functor.isoWhiskerLeft (coefficientChange P b) (modelScalarTower P c d) ≪≫
      modelScalarTower P b (c ≫ d) := by
  simp only [scalar_comp P p]
  rw [canonical_congr (adjunction P p) (Category.assoc b c d),
    canonical_assoc (adjunction P p b) (adjunction P p c) (adjunction P p d),
    after _ _ _ (adjunction P p d),before (adjunction P p b)]
  simp only [canonical_trans]

/-- 先頭の係数変更が恒等の場合の一致。 -/
theorem scalar_start :
    modelScalarTower P (𝟙 A) b ≪≫ eqToIso (congrArg (coefficientChange P) (Category.id_comp b)) =
      Functor.isoWhiskerRight (modelScalarUnit P A) (coefficientChange P b) ≪≫
      Functor.leftUnitor (coefficientChange P b) := by
  rw [scalar_comp P p,scalar_id P p,canonical_congr (adjunction P p) (Category.id_comp b),
    canonical_left (adjunction P p b),after _ _ _ (adjunction P p b)]
  simp only [canonical_trans]

/-- 末尾の係数変更が恒等の場合の一致。 -/
theorem scalar_finish :
    modelScalarTower P b (𝟙 B) ≪≫ eqToIso (congrArg (coefficientChange P) (Category.comp_id b)) =
      Functor.isoWhiskerLeft (coefficientChange P b) (modelScalarUnit P B) ≪≫
      Functor.rightUnitor (coefficientChange P b) := by
  rw [scalar_comp P p,scalar_id P p,canonical_congr (adjunction P p) (Category.comp_id b),
    canonical_right (adjunction P p b),before (adjunction P p b)]
  simp only [canonical_trans]

end SHIGURE.Transport.Multilinear.Mixed
