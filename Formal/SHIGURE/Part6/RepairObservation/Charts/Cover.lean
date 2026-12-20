import Formal.SHIGURE.Part6.RepairObservation.Charts.Selections
import Mathlib.Data.Set.Finite.Powerset

/-! # A finite cover by the chosen determinant charts

## Implementation notes

The cover need not be disjoint. All choices are drawn from the finite
collection of rank tests, so only finitely many loci occur. For each
locus its quotient and localization use precisely the higher equations
and the selected determinants. Only the proof of finiteness and the
pointwise partition use the larger set of all minors.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Topology

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {ι : Type*} {I : ι → Type*} {N : ι → Type*} {P : ι → Type*}
  {H : ι → Type*} {J : ι → Type*} [∀ i, Fintype (N i)] [∀ i, Fintype (H i)]
  (E : ∀ i, Equations R (I i) (N i) (P i) (H i) (J i))
  {t : PrimeSpectrum R} (p : ∀ i, (E i).Pivots t)

/-- One choice of each pivot for every scope and set of questions. -/
def jointConditions : Set R := ⋃ i, (p i).conditions

/-- Its points are exactly those satisfying each chosen chart at once. -/
theorem jointConditions_iff {φ : R →+* S} :
    Realizes (jointConditions E p) t φ ↔ ∀ i, Realizes (p i).conditions t φ := by
  refine ⟨fun h i => h.mono (Set.subset_iUnion (fun j => (p j).conditions) i), ?_⟩
  intro h
  constructor
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (h i).zero x hi
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (h i).unit x hi

/-- The coefficient map to the common chart specializes all the
regular formulas on every member of the family. -/
theorem joint_chart (i : ι) :
    Realizes (p i).conditions t (chartMap (jointConditions E p) t) :=
  (jointConditions_iff E p).mp (realizes_chart _ _) i

/-- The sets of points of the chosen charts of Proposition 21.13. -/
def chosenCover : Set (Set (PrimeSpectrum R)) :=
  {C | ∃ (t : PrimeSpectrum R) (p : ∀ i, (E i).Pivots t),
    C = {u | (Setoid.ker (pattern (jointConditions E p))) u t}}

variable [∀ i, Fintype (I i)] [∀ i, Fintype (P i)] [∀ i, Fintype (J i)]

/-- This chart only uses functions among the original rank tests. -/
theorem jointConditions_subset : jointConditions E p ⊆ jointTests E :=
  Set.iUnion_mono fun i => (p i).conditions_subset

/-- A member of the partition containing a point lies in any chosen
chart based at that point. -/
theorem part_subset_chart {C : Set (PrimeSpectrum R)} (hc : C ∈ partition E) (ht : t ∈ C) :
    C ⊆ {u | (Setoid.ker (pattern (jointConditions E p))) u t} := by
  intro u hu
  apply (pattern_eq_iff _ _ _).mpr
  have eq : pattern (jointTests E) u = pattern (jointTests E) t :=
    (Setoid.rel_iff_exists_classes (r := Setoid.ker (pattern (jointTests E)))).mpr
      ⟨C, hc, hu, ht⟩
  exact fun x hx => (pattern_eq_iff _ _ _).mp eq x (jointConditions_subset E p hx)

/-- Every point occurs, since the required pivots exist in its residue field. -/
theorem chosenCover_covers (t : PrimeSpectrum R) : ∃ C ∈ chosenCover E, t ∈ C := by
  let p := fun i => Classical.choice ((E i).exists_pivots t)
  exact ⟨_, ⟨t, p, rfl⟩, rfl⟩

variable [Finite ι]

/-- The number of possible locally closed charts is finite. -/
theorem chosenCover_finite : (chosenCover E).Finite := by
  have h := jointTests_finite E
  have h' : (⋃ Z ∈ 𝒫 (jointTests E), parts Z).Finite :=
    h.powerset.biUnion fun Z hz => parts_finite Z (h.subset hz)
  apply h'.subset
  rintro C ⟨t, p, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨_, jointConditions_subset E p, t, rfl⟩

/-- Each chart is locally closed, and throughout that chart all eight
ranks coincide for every scope and observation set. -/
theorem chosenCover_spec {C : Set (PrimeSpectrum R)} (hc : C ∈ chosenCover E) :
    IsLocallyClosed C ∧ IsConstructible C ∧
      ∀ u ∈ C, ∀ v ∈ C, ∀ i, ((E i).atPoint u).ranks = ((E i).atPoint v).ranks := by
  obtain ⟨t, p, e⟩ := hc
  have hZ := (jointTests_finite E).subset (jointConditions_subset E p)
  have hC : C ∈ parts (jointConditions E p) := ⟨t, e.symm ▸ rfl⟩
  have ht : t ∈ C := e.symm ▸ rfl
  refine ⟨parts_locallyClosed _ hZ hC, parts_constructible _ hZ hC, ?_⟩
  intro u hu v hv i
  have atPointRank (x) (hx : x ∈ C) :
      ((E i).atPoint x).ranks = ((E i).atPoint t).ranks :=
    (p i).ranks ((jointConditions_iff E p).mp (parts_realizes _ hC ht hx) i)
  exact (atPointRank u hu).trans (atPointRank v hv).symm

end SHIGURE.RepairCharts
