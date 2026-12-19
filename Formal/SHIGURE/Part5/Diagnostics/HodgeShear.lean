import Formal.SHIGURE.Part5.Diagnostics.HodgeTest
import Formal.SHIGURE.Part5.Diagnostics.ThreeMap

/-!
# 系16.16a　調和元を保たない複体同型

## Implementation notes

系16.16a 末尾で指定された二項を `Three.functor` で整数次数に零延長する。
次数 2 の零対象は標準内積を持つ零次元実空間で表示する。零微分の終域に
実数体を置いた `harmonic_axis` との一致は核の条件から示す。
行列の可逆性だけでは複体同型を与えないので、第一軸を固定する線形同値と
恒等射から短複体の自己同型を作る。
-/

open CategoryTheory CategoryTheory.Limits
open scoped InnerProductSpace

noncomputable section
namespace SHIGURE.Diagnostic.Hodge.Plane

/-- 系16.16a の二項に零対象を付けた短複体。微分は本文指定の第一軸への埋め込み。 -/
private def axisShort : ShortComplex (ModuleCat ℝ) :=
  ShortComplex.mk (ModuleCat.ofHom axis)
    (0 : ModuleCat.of ℝ Space ⟶ ModuleCat.of ℝ (EuclideanSpace ℝ (Fin 0))) comp_zero

/-- 系16.16a の標準内積を持つ二項から作る整数次数の複体。 -/
def D : CochainComplex (ModuleCat ℝ) ℤ := Three.complex axisShort

/-- 系16.16a の複体 `D` の零次微分。短複体の零延長の公式による。 -/
theorem D_d_zero : D.d 0 1 = ModuleCat.ofHom axis := Three.d_zero axisShort

/-- 系16.16a の複体 `D` の一次微分。二項の零延長による。 -/
theorem D_d_one : D.d 1 2 = 0 := Three.d_one axisShort

/-- 系16.16a の二項の次の次数は零次元実空間であり、零対象になる。 -/
theorem isZero_D_two : IsZero (D.X 2) :=
  ModuleCat.isZero_of_subsingleton (ModuleCat.of ℝ (EuclideanSpace ℝ (Fin 0)))

-- 複体の各項の内積は、加群に忘れる前の具体的な空間で指定する。
local notation "Δ₁" => laplacian (𝕜 := ℝ) (U := ℝ) (V := Space) (W := EuclideanSpace ℝ (Fin 0))
  (ModuleCat.Hom.hom (HomologicalComplex.d D 0 1)) (ModuleCat.Hom.hom (HomologicalComplex.d D 1 2))

local notation "ℋ" => harmonic (𝕜 := ℝ) (U := ℝ) (V := Space) (W := EuclideanSpace ℝ (Fin 0))
  (ModuleCat.Hom.hom (HomologicalComplex.d D 0 1)) (ModuleCat.Hom.hom (HomologicalComplex.d D 1 2))

/-- 系16.16a の複体 `D` に対する調和空間。零微分の終域の選択に依存しない。 -/
theorem harmonic_D :
    ℋ = harmonic axis (0 : Space →ₗ[ℝ] ℝ) := by
  rw [D_d_zero, D_d_one]
  change harmonic axis (0 : Space →ₗ[ℝ] EuclideanSpace ℝ (Fin 0)) = _
  ext v
  simp only [harmonic_iff, LinearMap.zero_apply]

/-- 系16.16a の第一軸の第二座標。せん断の逆と微分との可換性に使う。 -/
private theorem axis_second (t : ℝ) : axis t 1 = 0 := by
  simp [axis_apply, EuclideanSpace.single_apply]

/-- 系16.16a の一次成分。第二座標を第一軸方向に加え、同じ量を引いて戻す。 -/
def shear : Space ≃ₗ[ℝ] Space where
  toFun v := v + axis (v 1)
  invFun v := v - axis (v 1)
  map_add' x y := by simp only [PiLp.add_apply, map_add, add_add_add_comm x y]
  map_smul' c x := by simp only [PiLp.smul_apply, map_smul, smul_add, RingHom.id_apply]
  left_inv v := by simp [axis_second]
  right_inv v := by simp [axis_second]

/-- 系16.16a の微分の像は `shear` が各点を固定する。第一軸の第二座標の計算による。 -/
theorem shear_axis (t : ℝ) : shear (axis t) = axis t := by
  change axis t + axis (axis t 1) = _
  rw [axis_second, map_zero, add_zero]

/-- 系16.16a の複体同型。零次は恒等射、一次は `shear`、可換性は `shear_axis` による。 -/
def shearIso : D ≅ D :=
  Three.functor.mapIso (ShortComplex.isoMk (S₁ := axisShort) (S₂ := axisShort)
    (Iso.refl _) shear.toModuleIso (Iso.refl _)
    (by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun t => (shear_axis t).symm)
    (by exact isZero_D_two.eq_of_tgt _ _))

/-- 系16.16a の複体同型 `shearIso` の零次成分。本文の恒等写像を回収する。 -/
theorem shearIso_f_zero : shearIso.hom.f 0 = 𝟙 (ModuleCat.of ℝ ℝ) := rfl

/-- 系16.16a の複体同型 `shearIso` の一次成分と実平面上のせん断の同定。 -/
theorem shearIso_f_one : shearIso.hom.f 1 = ModuleCat.ofHom shear.toLinearMap := rfl

/-- 系16.16a の全ての一次コチェインに対する複体同型の座標式。 -/
theorem shearIso_apply (v : Space) :
    (show Space from shearIso.hom.f 1 v) 0 = v 0 + v 1 ∧
      (show Space from shearIso.hom.f 1 v) 1 = v 1 := by
  change (v + axis (v 1)) 0 = _ ∧ (v + axis (v 1)) 1 = _
  simp [axis_apply, EuclideanSpace.single_apply]

/-- 系16.16a の全ての一次コチェインに対する逆の複体同型の座標式。 -/
theorem shearIso_inv_apply (v : Space) :
    (show Space from shearIso.inv.f 1 v) 0 = v 0 - v 1 ∧
      (show Space from shearIso.inv.f 1 v) 1 = v 1 := by
  change (v - axis (v 1)) 0 = _ ∧ (v - axis (v 1)) 1 = _
  simp [axis_apply, EuclideanSpace.single_apply]

/-- 系16.16a の一次成分は第二基底ベクトルを二つの基底ベクトルの和に送る。 -/
theorem shear_second :
    shear (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 := by
  change EuclideanSpace.single 1 1 + axis ((EuclideanSpace.single 1 1 : Space) 1) = _
  simp [axis_apply, add_comm]

/-- 系16.16a 末尾の非ユニタリ性。標準基底の直交性が失われることから従う。 -/
theorem shear_not_unitary :
    shear.toLinearMap.toContinuousLinearMap ∉ unitary (Space →L[ℝ] Space) := by
  intro h
  have e := ContinuousLinearMap.inner_map_map_of_mem_unitary h (axis 1) (EuclideanSpace.single 1 1)
  change ⟪shear (axis 1), shear (EuclideanSpace.single 1 1)⟫_ℝ = _ at e
  rw [shear_axis, shear_second, axis_apply, one_smul] at e
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply] at e

/-- 系16.16a 末尾の反例。実際の複体同型が標準内積での調和元を非調和元へ送る。 -/
theorem shearIso_not_preserves_harmonic :
    EuclideanSpace.single 1 1 ∈ ℋ ∧
    (shearIso.hom.f 1 (EuclideanSpace.single 1 1 : Space) : Space) ∉ ℋ := by
  rw [harmonic_D]
  refine ⟨second_harmonic, ?_⟩
  change shear (EuclideanSpace.single 1 1) ∉ _
  rw [shear_second]
  exact sum_not_harmonic

/-- 系16.16a のせん断はラプラシアンと可換でない。核の元の像が核を外れるため。 -/
theorem shear_not_commute_laplacian : ¬ Function.Commute shear Δ₁ := by
  intro h
  have he : Δ₁ (EuclideanSpace.single 1 1) = 0 := shearIso_not_preserves_harmonic.1
  apply shearIso_not_preserves_harmonic.2
  change Δ₁ (shear (EuclideanSpace.single 1 1)) = 0
  rw [← h (EuclideanSpace.single 1 1), he, map_zero]

/-- 系16.16a のせん断は調和射影とも可換でない。第二基底ベクトルの像が射影で動く。 -/
theorem shear_not_commute_projection : ¬ Function.Commute shear (ℋ).starProjection := by
  intro h
  have he := Submodule.starProjection_eq_self_iff.mpr shearIso_not_preserves_harmonic.1
  apply shearIso_not_preserves_harmonic.2
  change shear (EuclideanSpace.single 1 1) ∈ ℋ
  apply Submodule.starProjection_eq_self_iff.mp
  rw [← h (EuclideanSpace.single 1 1), he]

end SHIGURE.Diagnostic.Hodge.Plane
