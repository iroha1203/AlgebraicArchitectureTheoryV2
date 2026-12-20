import Formal.SHIGURE.Part6.RepairObservation.Charts.Minors
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyClosed

/-! # The rank loci on the prime spectrum

## Implementation notes

A specified pivot gives the intersection of one basic open and the closed
locus of the next minors. Both pieces are constructible by finiteness of
the ordered selections. This works without imposing reducedness, and even
without a Noetherian hypothesis on the original ring.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix PrimeSpectrum Topology

variable {I : Type*} {N : Type*} {R : Type*} [CommRing R] {r : ℕ}

/-- There are only finitely many selected minors at a prescribed degree. -/
instance finitePivot [Finite I] [Finite N] : Finite (Pivot I N r) :=
  Finite.of_injective (fun p => (p.row, p.col)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl)

/-- Evaluation of a regular matrix at the actual residue field of a point. -/
def fiber (A : Matrix I N R) (t : PrimeSpectrum R) : Matrix I N t.asIdeal.ResidueField :=
  A.map (algebraMap R t.asIdeal.ResidueField)

/-- Evaluation of a selected determinant is the determinant of the
corresponding selected block in the fiber. -/
theorem eval_det (A : Matrix I N R) (t : PrimeSpectrum R) (p : Pivot I N r) :
    algebraMap R t.asIdeal.ResidueField (p.block A).det = (p.block (fiber A t)).det :=
  (algebraMap R t.asIdeal.ResidueField).map_det (p.block A)

/-- A point is on a specified determinantal equation exactly when the
associated minor vanishes in its residue field. -/
theorem det_zero_iff (A : Matrix I N R) (t : PrimeSpectrum R) (p : Pivot I N r) :
    (p.block (fiber A t)).det = 0 ↔ (p.block A).det ∈ t.asIdeal := by
  rw [← eval_det, Ideal.algebraMap_residueField_eq_zero]

/-- The closed equations and the distinguished principal open for one
specified pivot in Proposition 21.13. -/
def locus (A : Matrix I N R) (p : Pivot I N r) : Set (PrimeSpectrum R) :=
  (basicOpen (p.block A).det : Set (PrimeSpectrum R)) ∩
    ⋂ q : Pivot I N (r + 1), (basicOpen (q.block A).det : Set (PrimeSpectrum R))ᶜ

/-- A chart consists of exactly those points satisfying its pivot tests. -/
theorem mem_locus (A : Matrix I N R) (p : Pivot I N r) (t : PrimeSpectrum R) :
    t ∈ locus A p ↔ p.Valid (fiber A t) := by
  simp only [locus, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
    SetLike.mem_coe, mem_basicOpen, not_not, ← det_zero_iff]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨isUnit_iff_ne_zero.mpr h, fun i j => hh ⟨i, j⟩⟩
  · intro h
    exact ⟨h.unit.ne_zero, fun q => h.higher q.row q.col⟩

/-- Each minor chart is locally closed in the Zariski topology. -/
theorem locallyClosed_locus (A : Matrix I N R) (p : Pivot I N r) :
    IsLocallyClosed (locus A p) :=
  isOpen_basicOpen.isLocallyClosed.inter
    (isClosed_iInter (fun _ => isOpen_basicOpen.isClosed_compl)).isLocallyClosed

variable [Fintype I] [Fintype N]

/-- A specified chart is constructible on the prime spectrum. -/
theorem constructible_locus (A : Matrix I N R) (p : Pivot I N r) :
    IsConstructible (locus A p) :=
  isConstructible_basicOpen.inter
    (IsConstructible.iInter fun _ => isConstructible_basicOpen.compl)

/-- The scheme points of rank r are the union of these finitely many
charts, including the unique choice of empty rows and columns for r = 0. -/
theorem rank_locus (A : Matrix I N R) (r : ℕ) :
    {t : PrimeSpectrum R | (fiber A t).rank = r} =
      ⋃ p : Pivot I N r, locus A p := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, rank_eq_iff, mem_locus]

/-- The determinantal description makes every rank level constructible. -/
theorem constructible_rank (A : Matrix I N R) (r : ℕ) :
    IsConstructible {t : PrimeSpectrum R | (fiber A t).rank = r} := by
  rw [rank_locus]
  exact IsConstructible.iUnion (constructible_locus A)

end SHIGURE.RepairCharts
