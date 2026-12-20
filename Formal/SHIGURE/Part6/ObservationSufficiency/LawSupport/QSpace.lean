import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Diagonal
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Local

/-!
# 例20.15　零次差制限の余核と比較 q

## Implementation notes

定理16.25 の Q と q をそのまま使う。二点の差による同型は商の第一同型定理で
構成するので、後の代表 (0,1) の値を同型のもとで計算できる。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic Diagnostic.Gluing
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の Q_c。 -/
abbrev coarseQ := (coarseArea k).QSpace Λ (leftSet k) (rightSet k)

/-- 例20.15 の Q_f。 -/
abbrev fineQ := (fineArea k).QSpace Λ (leftFiber k) (rightFiber k)

/-- 例20.15 の粗い側の余核 Q_c は零空間。 -/
theorem coarseQ_zero : Subsingleton (coarseQ k Λ) :=
  Submodule.Quotient.subsingleton_iff.mpr
    (LinearMap.range_eq_top.mpr (rCoarse_surjective k Λ))

/-- 例20.15 の細かい側では Q_f は係数体と同型。 -/
def fineQEquiv : fineQ k Λ ≃ₗ[Λ] Λ :=
  (Submodule.quotEquivOfEq _ _ (range_residual k Λ)).trans
    ((residual k Λ).quotKerEquivOfSurjective (residual_surjective k Λ))

/-- 例20.15 の Q_f の同型は交差上の二成分の差を取る。 -/
theorem fineQEquiv_mk (z : ((fineMeet k).complex Λ).homology 0) :
    fineQEquiv k Λ (Submodule.Quotient.mk z) = residual k Λ z := by
  rw [fineQEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ z

/-- 例20.15 の q は二領域の実際の比較から誘導される。 -/
abbrev q : coarseQ k Λ →ₗ[Λ] fineQ k Λ :=
  (fineArea k).qMap (coarseArea k) Λ (collapse k true) (read k) (compatible k true)
    (maps k true) (maps_values k) (leftSet k) (rightSet k)

/-- 例20.15 の q は零空間から一次元空間への零写像。 -/
theorem q_zero : q k Λ = 0 := by
  apply LinearMap.ext
  intro x
  rw [(coarseQ_zero k Λ).elim x 0, map_zero, map_zero]

/-- 例20.15 の q の余核は一次元。 -/
def cokerQEquiv : Defect.Coker (q k Λ) ≃ₗ[Λ] Λ :=
  (Submodule.quotEquivOfEqBot _ (by rw [q_zero, LinearMap.range_zero])).trans
    (fineQEquiv k Λ)

end
end SHIGURE.LawSupport.Cycle
