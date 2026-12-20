import Formal.SHIGURE.Part6.RepairObservation.Charts.Partition
import Formal.SHIGURE.Part6.RepairObservation.Charts.Ring

/-! # A rank chart with exactly one chosen invertible minor

## Implementation notes

Theorem 21.12 can distinguish every zero pattern in a finite set of
minors. Proposition 21.13 instead prescribes only the determinant of
the pivot and the equations one degree higher. Keeping those functions
separate lets every other minor vary, including to first order over a
nonreduced ring. The same quotient and localization apply to this list.
-/

namespace SHIGURE.RepairCharts

open Matrix

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {I : Type*} {N : Type*} {r : ℕ} {t : PrimeSpectrum R} {φ : R →+* S}
  {A : Matrix I N R} {p : Pivot I N r}

/-- The pivot determinant and all determinants one degree higher. -/
def Pivot.conditions (p : Pivot I N r) (A : Matrix I N R) : Set R :=
  insert (p.block A).det (Set.range fun q : Pivot I N (r + 1) => (q.block A).det)

/-- A pivot at a point specifies a subcollection of the finite rank tests. -/
theorem Pivot.conditions_subset [Fintype I] [Fintype N] (hp : p.Valid (fiber A t)) :
    p.conditions A ⊆ tests A := by
  have hr := ((rank_eq_iff _ _).mpr ⟨p, hp⟩).ge.trans (fiber A t).rank_le_card_width
  rintro x (rfl | ⟨q, rfl⟩)
  · exact det_mem_tests A p (Nat.le_succ_of_le hr)
  · exact det_mem_tests A q (Nat.succ_le_succ hr)

/-- A point of the selected chart is precisely a matrix with invertible
pivot and vanishing higher minors, over every commutative target ring. -/
theorem pivot_iff (hp : p.Valid (fiber A t)) :
    Realizes (p.conditions A) t φ ↔ p.Valid (A.map φ) := by
  have hu : (p.block A).det ∉ t.asIdeal := fun e =>
    hp.unit.ne_zero ((det_zero_iff A t p).mpr e)
  have hz (q : Pivot I N (r + 1)) : (q.block A).det ∈ t.asIdeal :=
    (det_zero_iff A t q).mp (hp.higher q.row q.col)
  have e : φ (p.block A).det = (p.block (A.map φ)).det := φ.map_det (p.block A)
  constructor
  · intro h
    refine ⟨e ▸ h.unit _ (Set.mem_insert _ _) hu, ?_⟩
    intro i j
    let q : Pivot I N (r + 1) := ⟨i, j⟩
    exact (φ.map_det (q.block A)).symm.trans
      (h.zero _ (Set.mem_insert_of_mem _ ⟨q, rfl⟩) (hz q))
  · intro h
    constructor
    · rintro x (rfl | ⟨q, rfl⟩) hx
      · exact (hu hx).elim
      · exact (φ.map_det (q.block A)).trans (h.higher q.row q.col)
    · rintro x (rfl | ⟨q, rfl⟩) hx
      · rw [e]
        exact h.unit
      · exact (hx (hz q)).elim

/-- The rank of a field specialization on this chart equals the
specified rank. No minors of smaller degree have been fixed. -/
theorem Realizes.chosen_rank [Fintype I] [Fintype N] {k : Type*} [Field k] {f : R →+* k}
    (h : Realizes (p.conditions A) t f) (hp : p.Valid (fiber A t)) :
    (A.map f).rank = (fiber A t).rank :=
  ((rank_eq_iff _ _).mpr ⟨p, (pivot_iff hp).mp h⟩).trans
    ((rank_eq_iff _ _).mpr ⟨p, hp⟩).symm

/-- The quotient and localization by these functions have exactly the
universal property of the selected determinantal subscheme. -/
theorem pivot_iff_factors (hp : p.Valid (fiber A t)) :
    p.Valid (A.map φ) ↔
      ∃! ψ : ChartRing (p.conditions A) t →+* S, ψ.comp (chartMap (p.conditions A) t) = φ :=
  (pivot_iff hp).symm.trans realizes_iff_factors

end SHIGURE.RepairCharts
