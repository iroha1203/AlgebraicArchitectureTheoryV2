import Formal.SHIGURE.Part6.RepairObservation.Charts.Loci

/-! # The finite determinantal conditions defining regular charts

## Implementation notes

For a matrix of width n we record every minor through degree n+1. Thus the
same finite set of regular functions suffices for all rank tests, including
the equations at full column rank. A map out of the base ring realizing the
zero and unit conditions carries every selected pivot of the residue matrix
to a valid pivot. No division by an element that is merely nonzero is used.
-/

namespace SHIGURE.RepairCharts

open Matrix SHIGURE.Diagnostic.Betti

variable {I : Type*} {N : Type*} {R : Type*} [CommRing R] {S : Type*} [CommRing S]

/-- Regular functions whose zero pattern controls this matrix and its charts. -/
def tests [Fintype N] (A : Matrix I N R) : Set R :=
  Set.range fun z : Σ d : Fin (Fintype.card N + 2), Pivot I N d.val => (z.2.block A).det

/-- Only finitely many regular functions are tested for a finite matrix. -/
theorem tests_finite [Finite I] [Fintype N] (A : Matrix I N R) : (tests A).Finite :=
  Set.finite_range _

/-- Every degree required by Theorem 21.12 is among the recorded tests. -/
theorem det_mem_tests [Fintype N] (A : Matrix I N R) {r : ℕ} (p : Pivot I N r)
    (hr : r ≤ Fintype.card N + 1) : (p.block A).det ∈ tests A :=
  ⟨⟨⟨r, Nat.lt_succ_of_le hr⟩, p⟩, rfl⟩

/-- The equations for a ring valued point of a common determinantal chart.
A function nonzero at the specified point has to become a unit. -/
structure Realizes (Z : Set R) (t : PrimeSpectrum R) (φ : R →+* S) : Prop where
  /-- The equations of the closed subscheme hold in S. -/
  zero (x : R) : x ∈ Z → x ∈ t.asIdeal → φ x = 0
  /-- The distinguished open functions are invertible in S. -/
  unit (x : R) : x ∈ Z → x ∉ t.asIdeal → IsUnit (φ x)

namespace Realizes

variable {Z : Set R} {t : PrimeSpectrum R} {φ : R →+* S}

/-- Additional determinantal tests refine the same chart. -/
theorem mono (h : Realizes Z t φ) {Y : Set R} (hy : Y ⊆ Z) : Realizes Y t φ :=
  ⟨fun x hx => h.zero x (hy hx), fun x hx => h.unit x (hy hx)⟩

/-- The conditions persist under every further coefficient change. -/
theorem map (h : Realizes Z t φ) {T : Type*} [CommRing T] (ψ : S →+* T) :
    Realizes Z t (ψ.comp φ) where
  zero x hx e := (congrArg ψ (h.zero x hx e)).trans (map_zero ψ)
  unit x hx e := (h.unit x hx e).map ψ

/-- Each point on a part of the partition gives a ring-valued point of
the corresponding chart by its residue homomorphism. -/
theorem residue {u : PrimeSpectrum R} (e : ∀ x ∈ Z, x ∈ t.asIdeal ↔ x ∈ u.asIdeal) :
    Realizes Z t (algebraMap R u.asIdeal.ResidueField) where
  zero x hx h := Ideal.algebraMap_residueField_eq_zero.mpr ((e x hx).mp h)
  unit x hx h := isUnit_iff_ne_zero.mpr fun hz =>
    h ((e x hx).mpr (Ideal.algebraMap_residueField_eq_zero.mp hz))

variable [Fintype I] [Fintype N] {A : Matrix I N R} {r : ℕ}

/-- If the residue rank is at most r, the registered equations imply
literal vanishing at degree r+1 over the chart ring. -/
theorem higher (h : Realizes (tests A) t φ) (hr : r ≤ Fintype.card N)
    (ha : (fiber A t).rank ≤ r) : Vanishes (A.map φ) (r + 1) := by
  intro i j
  let q : Pivot I N (r + 1) := ⟨i, j⟩
  have he : (q.block A).det ∈ t.asIdeal :=
    (det_zero_iff A t q).mp ((vanishes_iff (fiber A t) r).mpr ha i j)
  exact (φ.map_det (q.block A)).symm.trans
    (h.zero _ (det_mem_tests A q (Nat.succ_le_succ hr)) he)

/-- Each pivot selected in the residue field gives an actual invertible
block and the higher equations on the chart, even with nilpotents. -/
theorem valid (h : Realizes (tests A) t φ) {p : Pivot I N r} (hp : p.Valid (fiber A t)) :
    p.Valid (A.map φ) := by
  have ha := (rank_eq_iff (fiber A t) r).mpr ⟨p, hp⟩
  have hr := ha.ge.trans (fiber A t).rank_le_card_width
  refine ⟨?_, h.higher hr ha.le⟩
  have he : (p.block A).det ∉ t.asIdeal := fun he =>
    hp.unit.ne_zero ((det_zero_iff A t p).mpr he)
  have e : φ (p.block A).det = (p.block (A.map φ)).det := φ.map_det (p.block A)
  rw [← e]
  exact h.unit _ (det_mem_tests A p (Nat.le_succ_of_le hr)) he

/-- There is a usable pivot of exactly the residue rank on this chart. -/
theorem exists_pivot (h : Realizes (tests A) t φ) :
    ∃ p : Pivot I N (fiber A t).rank, p.Valid (A.map φ) := by
  obtain ⟨p, hp⟩ := (rank_eq_iff (fiber A t) _).mp rfl
  exact ⟨p, h.valid hp⟩

/-- The common zero and unit conditions force rank constancy after
specialization to any field on the chart. -/
theorem rank {k : Type*} [Field k] {f : R →+* k} (h : Realizes (tests A) t f) :
    (A.map f).rank = (fiber A t).rank :=
  (rank_eq_iff _ _).mpr h.exists_pivot

end Realizes

end SHIGURE.RepairCharts
