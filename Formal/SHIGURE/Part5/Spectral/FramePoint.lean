import Formal.SHIGURE.Part5.Spectral.FrameGlobal
import Formal.SHIGURE.Part5.Geometry.ScalarChartMap
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# 定理D.8・16.32　幾何点での自己射と固有値

## Implementation notes

幾何点の像を覆う第6章の局所フレームを引き戻し、付録D.2 のチャートへの
係数射で大域特性多項式を評価する。固有値の列挙を選ぶと重複度を忘れる操作が
必要になるので、任意のフレームで一つの値が固有値となる条件を証明してから、
補題D.6 の根集合を記述する。ここでの計算には体の代数閉性は不要である。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {B : Scheme.{u}} {M : B.Modules} {n : ℕ} {Ω : Type u} [Field Ω]
  (A : End M) (hM : SchemeDescent.IsFiniteLocallyFreeOfRank M n) (x : Spec (.of Ω) ⟶ B)

/-- 定理D.8 の幾何点の評価射。付録D.2 の係数射が補題D.6 の茎の表示条件を満たす。 -/
theorem spec_toChartMap :
    Spec.map (CommRingCat.ofHom (Scalar.toChartMap x)) = x ≫ B.toSpecΓ := by
  simpa only [Category.id_comp] using Scalar.toChartMap_spec x

include hM in
/-- 定理D.8 の点上のフレームの存在。構成D.7 の指定階数の局所自由性と
体のスペクトラムが一点であることを使う。 -/
theorem exists_point_frame :
    Nonempty (Marked.freeModuleSheaf (Spec (.of Ω)) n ≅ (Scheme.Modules.pullback x).obj M) := by
  obtain ⟨V, f, hf, hx, ⟨e⟩⟩ := exists_module_frame M n hM (x (IsLocalRing.closedPoint Ω))
  have hr : Set.range x ⊆ Set.range f := by
    rintro _ ⟨t, rfl⟩
    have ht : t = IsLocalRing.closedPoint Ω := Subsingleton.elim (α := PrimeSpectrum Ω) _ _
    rw [ht]
    exact hx
  exact ⟨pullbackFrame f e (IsOpenImmersion.lift f x hr) ≪≫
    (Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac f x hr)).app M⟩

variable (e : Marked.freeModuleSheaf (Spec (.of Ω)) n ≅ (Scheme.Modules.pullback x).obj M)

/-- 構成D.7 の自己射を点上の任意のフレームに移し、標準同型で各成分を体の元にする。 -/
def pointMatrixIn : Matrix (Fin n) (Fin n) Ω :=
  (mat _ n (inFrame A x e)).map (Scheme.ΓSpecIso (.of Ω)).hom.hom

/-- 定理D.8 の各因子の特殊化。構成D.7 の指定階数で任意の点上のフレームを使える。 -/
theorem characteristic_map_pointMatrixIn :
    (characteristic A hM).map (Scalar.toChartMap x) = (pointMatrixIn A x e).charpoly := by
  change (characteristic A hM).map
    ((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp x.appTop.hom) = _
  rw [← Polynomial.map_map, characteristic_frame hM A x e, frameChar_eq, pointMatrixIn,
    Matrix.charpoly_map]

/-- 定理D.8 の固有値判定の補題。構成D.7 の各因子の根を体上の線形写像で判定する。 -/
theorem eval_characteristic_eq_zero_iff_hasEigenvalue_in (μ : Ω) :
    ((characteristic A hM).map (Scalar.toChartMap x)).eval μ = 0 ↔
      Module.End.HasEigenvalue (pointMatrixIn A x e).toLin' μ := by
  rw [characteristic_map_pointMatrixIn A hM x e, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', Polynomial.IsRoot.def]

/-- 定理D.8 の固有値の和集合に使う行列。フレームの存在は第6章の局所自由性による。 -/
def pointMatrix : Matrix (Fin n) (Fin n) Ω :=
  pointMatrixIn A x (exists_point_frame hM x).some

/-- 定理D.8・16.32 の固有値判定。構成D.7 の大域多項式の一因子を点で評価する。 -/
theorem eval_characteristic_eq_zero_iff_hasEigenvalue (μ : Ω) :
    ((characteristic A hM).map (Scalar.toChartMap x)).eval μ = 0 ↔
      Module.End.HasEigenvalue (pointMatrix A hM x).toLin' μ :=
  eval_characteristic_eq_zero_iff_hasEigenvalue_in A hM x (exists_point_frame hM x).some μ

/-- 定理D.8 の補題D.6 への接続。点のフレームを任意に選んでも相異なる固有値の集合は同じ。 -/
theorem values_characteristic :
    FiniteRoot.values (characteristic A hM) (Scalar.toChartMap x) =
      {μ | Module.End.HasEigenvalue (pointMatrixIn A x e).toLin' μ} := by
  ext μ
  exact FiniteRoot.mem_values.trans (eval_characteristic_eq_zero_iff_hasEigenvalue_in A hM x e μ)

end SHIGURE.Diagnostic.Spectral
