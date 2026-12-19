import Formal.SHIGURE.Part5.Transport.CoordinateTensor
import Formal.SHIGURE.Part5.Transport.TensorCharts

/-!
# 命題14.6c　座標を選び直した正方形

## Implementation notes

構成14.4 と同じく、各担体の線形同型をモデルごとに独立に選ぶ。
射への作用を共役で定めると比較は自然になる。逆方向の名前の翻訳に沿う
引き戻しを使う計算は、任意の引き戻しについても成立する。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

open Exact.TensorTest

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
    (v : SemanticChanges.TensorTheory.Interpretation Q P)
    {A B : CommAlgCat.{u} k} (b : A ⟶ B)
    (Y : Models P A → Q.signature.SortType → ModuleCat.{u} A)
    (t : ∀ (M : Models P A) s, M.obj.carrier (v.onSort s) ≃ₗ[A] Y M s)
    (Z : Models P B → Q.signature.SortType → ModuleCat.{u} B)
    (u : ∀ (M : Models P B) s, M.obj.carrier (v.onSort s) ≃ₗ[B] Z M s)

/-- 構成14.4 の共役を引き戻したモデルに適用する。 -/
def chart (M : Models P A) :=
  modelIso ((modelPullback v A).obj M) (Y M) (t M)

/-- 指定した座標での再添字づけ。 -/
def moved : Models P A ⥤ Models Q A where
  obj M := model ((modelPullback v A).obj M) (Y M) (t M)
  map {M N} f := (chart v Y t M).inv ≫ (modelPullback v A).map f ≫ (chart v Y t N).hom
  map_id M := by simp
  map_comp f g := by simp

/-- モデル別の座標の選択は標準の再添字づけからの自然同型を与える。 -/
def coordinates : modelPullback v A ≅ moved v Y t :=
  NatIso.ofComponents (chart v Y t) (by
    intro M N f
    change _ = (chart v Y t M).hom ≫ (chart v Y t M).inv ≫ _ ≫ _
    rw [Iso.hom_inv_id_assoc])

/-- 再選択した座標での解釈と係数変更の交換。 -/
def coordinateSquare :
    moved v Y t ⋙ coefficientChange Q b ≅ coefficientChange P b ⋙ moved v Z u :=
  (Functor.isoWhiskerRight (coordinates v Y t) (coefficientChange Q b)).symm ≪≫
    eqToIso (model_coefficient_square v b) ≪≫
    Functor.isoWhiskerLeft (coefficientChange P b) (coordinates v Z u)

/-- 正方形の成分を両側の座標変更により計算する。 -/
theorem coordinate_app (M : Models P A) :
    (coordinateSquare v b Y t Z u).hom.app M =
      (coefficientChange Q b).map (chart v Y t M).inv ≫
        (eqToIso (model_coefficient_square v b)).hom.app M ≫
        (chart v Z u ((coefficientChange P b).obj M)).hom := rfl

/-- 命題14.6c の末尾の公式。元の座標の逆を係数拡張し、新しい座標を適用する。 -/
theorem coordinate_tmul (M : Models P A) (s) (x : Y M s) (r : B) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    ((coordinateSquare v b Y t Z u).hom.app M).hom.onSort s (r ⊗ₜ[A] x) =
      u ((coefficientChange P b).obj M) s (r ⊗ₜ[A] (t M s).symm x) := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  rw [coordinate_app]
  change u ((coefficientChange P b).obj M) s (((eqToIso (model_coefficient_square v b)).hom.app M).hom.onSort s
    (((t M s).symm.toLinearMap.baseChange B) (r ⊗ₜ[A] x))) = _
  rw [tensor_interchange_onSort]
  rfl

/-- 座標の正方形を標準座標の同型の共役で表す。 -/
theorem coordinateSquare_eq : coordinateSquare v b Y t Z u =
    (Functor.isoWhiskerRight (coordinates v Y t) (coefficientChange Q b)).symm ≪≫
      eqToIso (model_coefficient_square v b) ≪≫
      Functor.isoWhiskerLeft (coefficientChange P b) (coordinates v Z u) := rfl

end SHIGURE.Transport.Multilinear.Mixed
