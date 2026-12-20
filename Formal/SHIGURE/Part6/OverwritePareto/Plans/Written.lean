import Formal.SHIGURE.Part6.OverwritePareto.Plans.Family
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Alignment
import Formal.SHIGURE.Part6.OverwritePareto.Specified.Answers
import Mathlib.Logic.Equiv.Option

/-! # Ordered answers and actual overwritten operations

## Implementation notes

Theorem 21.34 with prescribed edge sets. An answer writes one
constant to each selected edge. The semantics checks the resulting
operations on all states. Even when the linear parts disagree, a
negative reply excludes every physical replacement.
-/

namespace SHIGURE.Ariadne.Network.Primitives

open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Pareto Matrix
universe u w t r s
variable {R : Type u} [CommRing R] {n d m : ℕ}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R (Fin n → R) (Fin d → R) W)
  (K : Finset (Edge V))

/-- Theorem 21.28 tested directly on the physical operations. -/
def Writes (v : Fin n → R) : Option (↥K → Fin d → R) → Prop
  | none => ¬ ∃ g, D.IsReplacement K v g
  | some a => D.IsReplacement K v (D.overwrite K a v)

/-- A replacement answer must implement every face law. -/
theorem writes_some (v : Fin n → R) (a : ↥K → Fin d → R) :
    D.Writes K v (some a) ↔ D.Laws K a v := D.isReplacement_iff K a v

/-- Conversely, failure is possible exactly when no written array works. -/
theorem writes_none (v : Fin n → R) :
    D.Writes K v none ↔ ¬ ∃ a, D.Laws K a v := by
  change (¬ ∃ g, D.IsReplacement K v g) ↔ _
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, (D.operationValues K v ⟨g, hg⟩).property⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, (D.isReplacement_iff K a v).mpr ha⟩

variable {p : ℕ} (cols : Fin p ≃ ↥K × Fin d) (rows : Fin m ≃ W.F × Fin d)

/-- Use the same column order to write the original edges. -/
def writeOrder (R : Type u) [CommRing R] :
    Option (Fin p → R) ≃ Option (↥K → Fin d → R) :=
  Equiv.optionCongr (blockOrder R cols).symm.toEquiv

omit [DecidableEq (Edge V)] in
/-- Ordered output entries are exactly the values written at zero. -/
theorem writeOrder_some (a : Fin p → R) :
    writeOrder K cols R (some a) = some (fun e i => a (cols.symm (e,i))) := rfl

/-- Theorem 21.34. If the linear parts agree, both the successful and
the impossible answers are transported by the same input-independent order. -/
theorem ordered_writes
    (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))
    (v : Fin n → R) (z : Option (Fin p → R)) :
    (equation (D.matrixD K cols rows) (D.matrixB K (Equiv.refl _) rows)
      (D.matrixBase K rows)).Valid v z ↔ D.Writes K v (writeOrder K cols R z) := by
  have he (a : Fin p → R) :
      D.Laws K ((blockOrder R cols).symm a) v ↔
        (D.matrixD K cols rows).mulVec a =
          D.matrixBase K rows + (D.matrixB K (Equiv.refl _) rows).mulVec v :=
    D.matrix_equation_iff K cols (Equiv.refl _) rows align a v
  cases z with
  | some a => exact (he a).symm.trans (D.writes_some K v _).symm
  | none =>
    refine Iff.trans ?_ (D.writes_none K v).symm
    apply not_congr
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨_, (he a).mpr ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨blockOrder R cols a, (he _).mp ?_⟩
      rw [LinearEquiv.symm_apply_apply]
      exact ha

end SHIGURE.Ariadne.Network.Primitives
