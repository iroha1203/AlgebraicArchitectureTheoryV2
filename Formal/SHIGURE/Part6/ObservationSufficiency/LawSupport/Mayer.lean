import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.QSpace
import Formal.SHIGURE.Part5.Diagnostics.GlobalQuot

/-!
# 例20.15　定理16.25 の余核の同定

## Implementation notes

式 (16.25a) の左の包含の単射性と中項での完全性を使う。Z が零であるため
包含は全射にもなる。この同型は Q_f の代表を連結像の類へ送るので、
同じ次元の空間の間で同型を選び直す必要がない。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic Diagnostic.Gluing Diagnostic.Defect
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の和集合上の大域比較の余核。 -/
abbrev globalCoker := Coker (regionalOne k Λ (leftSet k ∪ rightSet k))

/-- 例20.15 の式 (16.25a) の余核の包含。 -/
abbrev enterCoker : Coker (q k Λ) →ₗ[Λ] globalCoker k Λ :=
  (fineArea k).includeQ (coarseArea k) Λ (collapse k true) (read k)
    (compatible k true) (maps k true) (maps_values k) (leftSet k) (rightSet k)

/-- 例20.15 の大域比較に定理16.25 を適用して得る包含は同型。 -/
theorem enterCoker_bijective : Function.Bijective (enterCoker k Λ) := by
  constructor
  · exact (fineArea k).includeQ_injective (coarseArea k) Λ (collapse k true) (read k)
      (compatible k true) (maps k true) (maps_values k) (leftSet k) (rightSet k)
      (left_bijective k Λ) (right_bijective k Λ)
  · intro z
    have h := (fineArea k).includeQ_projectZ_exact (coarseArea k) Λ (collapse k true)
      (read k) (compatible k true) (maps k true) (maps_values k) (leftSet k) (rightSet k)
      (left_bijective k Λ) (right_bijective k Λ)
    apply (h z).mp
    exact Subtype.ext ((coarse_meet_zero k Λ).elim _ _)

/-- 例20.15 の大域比較の余核は q の余核に一致する。 -/
def globalEquiv : Coker (q k Λ) ≃ₗ[Λ] globalCoker k Λ :=
  LinearEquiv.ofBijective (enterCoker k Λ) (enterCoker_bijective k Λ)

/-- 例20.15 の余核の同型は実セル交差の類を連結像へ送る。 -/
theorem globalEquiv_mk (z : ((fineMeet k).complex Λ).homology 0) :
    globalEquiv k Λ (Submodule.Quotient.mk (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk (((fineArea k).delta Λ (leftFiber k) (rightFiber k) 0).hom z) :=
  (fineArea k).includeQ_mk (coarseArea k) Λ (collapse k true) (read k)
    (compatible k true) (maps k true) (maps_values k) (leftSet k) (rightSet k) z

end
end SHIGURE.LawSupport.Cycle
