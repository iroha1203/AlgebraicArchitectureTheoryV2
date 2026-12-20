import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Glue
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Connect
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Union
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Full
import Formal.SHIGURE.Part5.Diagnostics.MayerMaps

/-!
# 例20.15　交差の零次から全支持の周期 1 への連結射

## Implementation notes

式 (16.24b) の連結像を貼り合わせで計算し、支持が一致する複体同士の
同型で定理20.14 の周期の同型へ渡す。これにより符号も含めた代表元の
公式と、全支持の一次を生成することが同じ類について成立する。
-/

namespace SHIGURE.LawSupport.Cycle

open CategoryTheory Diagnostic Diagnostic.Gluing HomologicalComplex
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の連結射は定理16.24 のものである。 -/
abbrev delta := ((fineArea k).delta Λ (leftFiber k) (rightFiber k) 0).hom

/-- 例20.15 の連結射は (0,1) の類を和集合の一点支持の類に送る。 -/
theorem delta_z :
    delta k Λ (z k Λ) = classOf ((unionArea k).complex Λ) 1 (unionCycle k Λ) :=
  connecting_class ((fineArea k).short Λ (leftFiber k) (rightFiber k))
    (singleClosed (fineMeet k) Λ (zeta k Λ)) (lifted k Λ) (unionCycle k Λ)
    (lift_restrict k Λ) (lift_glue k Λ)

/-- 例20.15 の和集合を定理20.14 の全支持に移す一次の同型。 -/
def unionOne : ((unionArea k).complex Λ).homology 1 ≃ₗ[Λ] H1 k Λ :=
  ((homologyFunctor (ModuleCat.{r} Λ) (ComplexShape.up ℤ) 1).mapIso
    (unionIso k Λ)).toLinearEquiv

/-- 例20.15 の連結像は定理20.14 の a₀ で値 1 の類。 -/
theorem delta_pulse :
    unionOne k Λ (delta k Λ (z k Λ)) = edgeClass k Λ (pulse k Λ 1) := by
  rw [delta_z]
  change homologyMap (unionIso k Λ).hom 1 (classOf _ 1 (unionCycle k Λ)) =
    classOf _ 1 (cocycle k Λ (pulse k Λ 1))
  rw [homologyMap_classOf]
  apply congrArg (classOf _ 1)
  apply Subtype.ext
  rw [mapCocycle_val]
  exact unionIso_edge k Λ

/-- 例20.15 の連結像の周期は 1。 -/
theorem delta_period :
    periodEquiv k Λ (unionOne k Λ (delta k Λ (z k Λ))) = 1 := by
  rw [delta_pulse, period_class, per_pulse]

/-- 例20.15 の連結像は非零。 -/
theorem delta_ne : delta k Λ (z k Λ) ≠ 0 := by
  intro h
  apply pulse_ne k Λ
  rw [← delta_pulse, h, map_zero]

/-- 例20.15 の全支持の H¹ のどの類もこの連結像のスカラー倍。 -/
theorem delta_generates (y : H1 k Λ) :
    y = periodEquiv k Λ y • unionOne k Λ (delta k Λ (z k Λ)) := by
  rw [delta_pulse]
  exact generated k Λ y

end
end SHIGURE.LawSupport.Cycle
