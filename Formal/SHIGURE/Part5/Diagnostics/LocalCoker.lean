import Formal.SHIGURE.Part5.Diagnostics.LocalProjection
import Formal.SHIGURE.Part5.Diagnostics.LocalSum

/-!
# 定理16.6　退化部分の一次ホモロジーと余核

## Implementation notes

垂直サイクルの包含による全射を、粗頂点のファイバーの直和に移す。合成の核を計算し標準の余核に降ろす。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の局所ホモロジーの直和から退化部分への写像。 -/
def fromW : W m hm →ₗ[ℚ] (L m hm).homology 1 :=
  (equivL m hm).symm.toLinearMap.comp ((j m hm).comp (θ m hm).symm.toLinearMap)

/-- 定理16.6 の垂直部分の類における公式。 -/
theorem fromW_θ (z : HV m hm) :
    equivL m hm (fromW m hm (θ m hm z)) = j m hm z := by
  simp [fromW]

/-- 定理16.6 の局所ホモロジーから退化部分への全射性。 -/
theorem fromW_surjective : Function.Surjective (fromW m hm) :=
  (equivL m hm).symm.surjective.comp
    ((j_surjective m hm).comp (θ m hm).symm.surjective)

/-- 定理16.6 の局所ホモロジーの類が退化部分で消えるのは κ の像に属するとき。 -/
theorem ker_fromW : LinearMap.ker (fromW m hm) = LinearMap.range (κ m hm) := by
  ext w
  obtain ⟨z,rfl⟩ := (θ m hm).surjective w
  rw [LinearMap.mem_ker, ← (equivL m hm).injective.eq_iff, fromW_θ, map_zero,
    ← LinearMap.mem_ker, ker_j]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,rfl⟩
  · rintro ⟨y,h⟩
    exact ⟨y,(θ m hm).injective h⟩

/-- 定理16.6 の κ の余核から H₁(L) への自然同型。 -/
def cokerEquiv : (W m hm ⧸ LinearMap.range (κ m hm)) ≃ₗ[ℚ] (L m hm).homology 1 :=
  (Submodule.quotEquivOfEq _ _ (ker_fromW m hm).symm).trans
    ((fromW m hm).quotKerEquivOfSurjective (fromW_surjective m hm))

/-- 定理16.6 の余核同型は垂直サイクルの包含で与えられる。 -/
theorem cokerEquiv_θ (v : LinearMap.ker (A m)) :
    equivL m hm (cokerEquiv m hm (Submodule.Quotient.mk (θ m hm (vClass m hm v)))) =
      lClass m hm (cycleL m v) :=
  (fromW_θ m hm _).trans (j_vClass m hm v)

end SHIGURE.Diagnostic.Image
