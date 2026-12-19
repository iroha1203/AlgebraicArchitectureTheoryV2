import Formal.SHIGURE.Part5.Arithmetic.Residue

/-!
# 定理C.5　合同解から得た整数代表と右辺の差

## Implementation notes

各成分の差が法 `g` で零になることを中国剰余同型の単射性から示す。
後続の修復行列に渡す整数ベクトルを一意に指定するため、存在量化を避けて
差の各成分を `g` で割った商を明記する。法 1 も同じ証明で扱える。
-/

open Matrix
namespace SHIGURE.IntegerRegulator

/-- 定理C.5 の逆方向で `z - Aa = g y` を与える `crtLift` の API 補題。
有限の列添字、整数行列と右辺は付録 C.5 の基底表示に由来する。
補題C.4 の正整数を任意の非零自然数 `g` に一般化し、定理C.5 で選ぶ
各素数冪の合同解 `s` とその方程式 `hs` を用いる。 -/
theorem crt_difference {I J : Type*} [Fintype I] (A : Matrix J I ℤ) (z : J → ℤ)
    (g : ℕ) (hg : g ≠ 0) (s : Residues g I)
    (hs : ∀ p : g.primeFactors, A.map (Int.castRingHom (ZMod (primePart g p))) *ᵥ s p =
      fun j => (z j : ZMod (primePart g p))) :
    z - A *ᵥ crtLift g hg s = (g : ℤ) • (fun j => (z j - (A *ᵥ crtLift g hg s) j) / (g : ℤ)) := by
  funext j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine (Int.mul_ediv_cancel_of_dvd ?_).symm
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp
  apply (ZMod.equivPi g hg).injective
  rw [map_intCast, map_zero]
  funext p
  change ((z j - (A *ᵥ crtLift g hg s) j : ℤ) : ZMod (primePart g p)) = 0
  rw [Int.cast_sub, sub_eq_zero]
  have hp : Int.castRingHom (ZMod (primePart g p)) ∘ crtLift g hg s = s p :=
    funext (crtLift_spec g hg s p)
  change _ = Int.castRingHom (ZMod (primePart g p)) ((A *ᵥ crtLift g hg s) j)
  rw [RingHom.map_mulVec, hp, hs p]

end SHIGURE.IntegerRegulator
