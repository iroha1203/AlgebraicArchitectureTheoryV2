import Formal.SHIGURE.Part5.Geometry.EtaleRootFiber
import Formal.SHIGURE.Part5.Geometry.RootTensor

/-!
# 補題D.6　パラメータ環上の根スキームへの射と二つの射影

## Implementation notes

幾何点での多項式を元の係数環から直接計算し、パラメータ環を経由する係数変更とは
`map_dvd_map` で比較する。こうすれば二段の係数変更で得た多項式の等式に沿って
根代数を移送せずに、冪等元の評価と幾何ファイバーの二つの射影を比較できる。
-/

open CategoryTheory AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable {A D Ω : Type u} [CommRing A] [CommRing D] [Field Ω] [Algebra A D] [Algebra A Ω]
  (P : A[X]) (f : D →ₐ[A] Ω)

/-- 補題D.6 の幾何点を通るパラメータ環上の根スキームへの射。
指定された点が基底上にあることを代数準同型 `f` で表す。 -/
abbrev parameterMap :=
  Spec.map (ofHom (AdjoinRoot.map f.toRingHom _ _ (map_dvd_map P f)))

/-- 補題D.6 の `parameterMap` の第一射影。係数上では指定した点への評価になる。 -/
theorem parameterMap_fst :
    parameterMap P f ≫ projection (P.map (algebraMap A D)) =
      projection (P.map (algebraMap A Ω)) ≫ Spec.map (ofHom f.toRingHom) := by
  change Spec.map _ ≫ Spec.map (ofHom (AdjoinRoot.of _)) =
    Spec.map (ofHom (AdjoinRoot.of _)) ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp,
    ← ofHom_comp, ← ofHom_comp]
  congr 2
  exact RingHom.ext (AdjoinRoot.map_of f.toRingHom _ _ (map_dvd_map P f))

/-- 補題D.6 の `parameterMap` の第二射影。代数準同型が元の係数を保つため、
パラメータ環を経由しても同じ根を元の根スキームへ送る。 -/
theorem parameterMap_snd :
    parameterMap P f ≫ rootMap P (algebraMap A D) = rootMap P (algebraMap A Ω) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← ofHom_comp]
  congr 2
  ext <;> simp

end SHIGURE.SmallEtale
