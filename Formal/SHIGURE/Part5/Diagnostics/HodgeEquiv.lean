import Formal.SHIGURE.Part5.Diagnostics.HodgeClass

/-!
# 定理16.16　コホモロジー類の一意な調和代表

## Implementation notes

本文の有限次元内積を隣接三項の座標 `i`、`j`、`k` で指定する。
次元の一致から同型を選ぶと、各調和元がどの類に対応するかは定まらない。
そこで元の複体で類を取る `harmonicClass` の全単射性を証明し、
逆写像の値を任意の閉代表の直交射影で計算する。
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

/-- 定理16.16 の調和代表の一意性。微分の像に入る調和元は自身に直交し、
本文の内積の正定値性から消える。 -/
theorem harmonicClass_injective : Function.Injective (harmonicClass D n i j k) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  rw [harmonicClass_apply, classOf_eq_zero_iff] at hx
  obtain ⟨y, hy⟩ := hx
  have him : x.val ∈ LinearMap.range a := by
    refine ⟨i y, ?_⟩
    rw [differential_apply]
    exact (congrArg j hy).trans (harmonicCycle_apply D n i j k x)
  have ho := (harmonic_eq_orthogonal a b).le x.property
  rw [Submodule.mem_orthogonal] at ho
  exact Subtype.ext (inner_self_eq_zero.mp (ho _ (Submodule.mem_sup_left him)))

/-- 定理16.16 の閉元の分解から調和射影が類を保つことを示す。
座標での複体条件は `differential_comp`、閉性は `x` の所属条件から従う。 -/
theorem harmonicClass_projection (x : LinearMap.ker (D.d n (n+1)).hom) :
    harmonicClass D n i j k (projection D n i j k x) = classOf D n x := by
  have hx : b (j x.val) = 0 := by
    rw [differential_apply]
    exact (congrArg k (LinearMap.mem_ker.mp x.property)).trans (map_zero k)
  obtain ⟨c, hc⟩ := exists_eq_add_harmonicProjection a b
    (differential_comp D n i j k) (j x.val) hx
  rw [harmonicClass_apply, eq_comm, ← sub_eq_zero, ← map_sub, classOf_eq_zero_iff]
  refine ⟨i.symm c, j.injective ?_⟩
  change j (D.d (n-1) n (i.symm c)) =
    j (x.val - (harmonicCycle D n i j k (projection D n i j k x)).val)
  rw [← differential_apply _ i j, LinearEquiv.apply_symm_apply, map_sub,
    harmonicCycle_apply, projection_val]
  exact (sub_eq_iff_eq_add.mpr hc).symm

/-- 定理16.16 の主同型。本文の有限次元内積複体において各類の閉代表を
`classOf_surjective` で取り、その調和射影で全射性を得る。 -/
def harmonicEquiv : harmonic a b ≃ₗ[𝕜] D.homology n :=
  LinearEquiv.ofBijective (harmonicClass D n i j k)
    ⟨harmonicClass_injective D n i j k, by
      intro z
      obtain ⟨x, rfl⟩ := classOf_surjective D n z
      exact ⟨projection D n i j k x, harmonicClass_projection D n i j k x⟩⟩

/-- 定理16.16 の `harmonicEquiv` の順方向。本文の内積で調和な元をその類に送る。 -/
theorem harmonicEquiv_apply (x : harmonic a b) :
    harmonicEquiv D n i j k x = harmonicClass D n i j k x := rfl

/-- 定理16.16 の `harmonicEquiv` の逆方向。本文の有限次元内積での射影は、
どの閉代表 `x` を使っても同じ調和代表を与える。 -/
theorem harmonicEquiv_symm_classOf (x : LinearMap.ker (D.d n (n+1)).hom) :
    (harmonicEquiv D n i j k).symm (classOf D n x) = projection D n i j k x := by
  apply (harmonicEquiv D n i j k).injective
  rw [LinearEquiv.apply_symm_apply, harmonicEquiv_apply, harmonicClass_projection]

end SHIGURE.Diagnostic.Hodge
