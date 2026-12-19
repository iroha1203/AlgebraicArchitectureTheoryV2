import Formal.SHIGURE.Part5.Arithmetic.IntegralMap

/-!
# 定理C.7　整数コサイクルと調和格子

## Implementation notes

補題C.6 を適用する際は整数格子と実微分の核の共通部分を使う。
この部分格子を整数複体の核の埋め込み像と同定し、調和空間の部分集合として
その射影像を補題C.4 の `harmonicPart` の値域と比較する。
-/

open Module
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {U V W K : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (k : (changeRing C ℝ).X (n+1) ≃ₗ[ℝ] W)
    (c : Basis K ℤ (C.X (n+1)))

local notation "Z" => integralLattice C n j ⊓
  Submodule.restrictScalars ℤ (LinearMap.ker (realD C n (n+1) j k))

include c in
/-- 定理C.7 の整数コサイクル格子。本文の次の次数の整数基底から
`embed_injective` を得ると、実微分の核に入る整数元が元の複体でも閉じていると分かる。 -/
theorem cycleLattice_eq :
    Z = (LinearMap.ker (C.d n (n+1)).hom).map (embed C n j) := by
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    change realD C n (n+1) j k (embed C n j z) = 0 at hz
    rw [real_d_embed] at hz
    exact ⟨z, LinearMap.mem_ker.mpr (embed_injective C (n+1) k c
      (hz.trans (map_zero _).symm)), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, rfl⟩, ?_⟩
    change realD C n (n+1) j k (embed C n j z) = 0
    rw [real_d_embed, LinearMap.mem_ker.mp hz, map_zero]

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

local notation "H" => Hodge.harmonic (realD C (n-1) n i j) (realD C n (n+1) j k)

include c in
/-- 定理C.7 で調和レギュレータを測る格子は `harmonicPart` の値域に一致する。
本文の有限次元内積から直交射影を得て、次の次数の整数基底を `cycleLattice_eq` に使う。 -/
theorem harmonicLattice_eq :
    (↑((Z).map ((H).orthogonalProjection.toLinearMap.restrictScalars ℤ)) : Set H) =
      Set.range (harmonicPart C n i j k) := by
  rw [cycleLattice_eq C n j k c]
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨embed C n j z.val, ⟨z.val, z.property, rfl⟩, rfl⟩

end SHIGURE.IntegerRegulator
