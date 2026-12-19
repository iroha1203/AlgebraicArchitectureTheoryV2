import Formal.SHIGURE.Part5.Diagnostics.HodgeEquiv

/-!
# 定理16.16　任意の次数での最小化

## Implementation notes

原像を内積空間の座標だけで表示すると、整数補正の読み取りと比較する際に元の複体上の補正を見失う。座標の全射性から元の零次または任意次数の原像に戻し、達成と下界を示す。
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

/-- 定理16.16 の閉元の調和射影が零となる条件は元の類が零となること。 -/
theorem projection_eq_zero_iff (x : LinearMap.ker (D.d n (n+1)).hom) :
    projection D n i j k x = 0 ↔ classOf D n x = 0 := by
  rw [← harmonicEquiv_symm_classOf, EmbeddingLike.map_eq_zero_iff]

/-- 定理16.16 の最小残差等式を元の複体の任意次数で実現する。
閉性は入力の核条件から、隣り合う微分の合成条件は複体の公理から従う。 -/
theorem isLeast_residual (x : LinearMap.ker (D.d n (n+1)).hom) :
    IsLeast (Set.range (fun c : D.X (n-1) => ‖j (x.val - D.d (n-1) n c)‖))
      ‖(projection D n i j k x).val‖ := by
  have hx : b (j x.val) = 0 := by
    rw [differential_apply, show D.d n (n+1) x.val = 0 from x.property,map_zero]
  have hm := isLeast_norm_sub a b (differential_comp D n i j k) (j x.val) hx
  rw [projection_val]
  constructor
  · obtain ⟨c,hc⟩ := hm.1
    obtain ⟨z,rfl⟩ := i.surjective c
    refine ⟨z,?_⟩
    dsimp only
    rw [map_sub,← differential_apply _ i j]
    exact hc
  · rintro _ ⟨c,rfl⟩
    apply hm.2
    exact ⟨i c, by dsimp only; rw [differential_apply,map_sub]⟩

/-- 定理16.16 の最小残差零は元の複体のコホモロジー類の消滅を判定する。 -/
theorem norm_projection_eq_zero_iff (x : LinearMap.ker (D.d n (n+1)).hom) :
    ‖(projection D n i j k x).val‖ = 0 ↔ classOf D n x = 0 := by
  rw [norm_eq_zero,← projection_eq_zero_iff D n i j k x]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end SHIGURE.Diagnostic.Hodge
