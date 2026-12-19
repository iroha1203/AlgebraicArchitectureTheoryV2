import Formal.SHIGURE.Part5.Diagnostics.HodgeCoordinates

/-!
# 定理16.16　調和元から閉元とその類への写像

## Implementation notes

第16章の `classOf` を使って元の複体の類と結ぶ。内積座標で別の商を取ると、診断複体で指定した類との比較がさらに必要となる。
-/

open CategoryTheory
universe u r
noncomputable section
namespace SHIGURE.Diagnostic.Hodge
variable {𝕜 : Type r} [RCLike 𝕜] {U V W : Type*}
  [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V] [InnerProductSpace 𝕜 W]
  [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
  (D : CochainComplex (ModuleCat.{u} 𝕜) ℤ) (n : ℤ)
  (i : D.X (n-1) ≃ₗ[𝕜] U) (j : D.X n ≃ₗ[𝕜] V) (k : D.X (n+1) ≃ₗ[𝕜] W)

local notation "a" => differential (D.d (n-1) n) i j
local notation "b" => differential (D.d n (n+1)) j k

/-- 定理16.16 の調和元を元の複体の閉元へ戻す。閉性はラプラシアンの核の特徴づけによる。 -/
def harmonicCycle : harmonic a b →ₗ[𝕜] LinearMap.ker (D.d n (n+1)).hom :=
  (j.symm.toLinearMap.comp (harmonic a b).subtype).codRestrict _ fun x => by
    rw [LinearMap.mem_ker]
    change D.d n (n+1) (j.symm x.val) = 0
    apply k.injective
    rw [map_zero,← differential_apply _ j k,LinearEquiv.apply_symm_apply]
    exact ((harmonic_iff a b _).mp x.property).1

/-- 定理16.16 の調和元の座標を取り戻す。 -/
theorem harmonicCycle_apply (x : harmonic a b) :
    j (harmonicCycle D n i j k x).val = x.val :=
  j.apply_symm_apply _

/-- 定理16.16 の調和元をそのコホモロジー類へ送る自然な写像。 -/
def harmonicClass : harmonic a b →ₗ[𝕜] D.homology n :=
  (classOf D n).comp (harmonicCycle D n i j k)

/-- 定理16.16 の自然な写像を閉元の類で計算する。 -/
theorem harmonicClass_apply (x : harmonic a b) :
    harmonicClass D n i j k x = classOf D n (harmonicCycle D n i j k x) := rfl

/-- 定理16.16 の閉元の調和射影。閉元は元の複体で与える。 -/
def projection (x : LinearMap.ker (D.d n (n+1)).hom) : harmonic a b :=
  ⟨(harmonic a b).starProjection (j x.val), Submodule.starProjection_apply_mem _ _⟩

/-- 定理16.16 の閉元の調和成分を内積座標で計算する。 -/
theorem projection_val (x : LinearMap.ker (D.d n (n+1)).hom) :
    (projection D n i j k x).val = (harmonic a b).starProjection (j x.val) := rfl

end SHIGURE.Diagnostic.Hodge
