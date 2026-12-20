import Formal.SHIGURE.Part6.RepairObservation.Charts.Charts
import Mathlib.Data.Setoid.Partition

/-! # A finite constructible partition from regular functions

## Implementation notes

The equalities of zero patterns form the kernel setoid of a map into a
finite powerset. Its classes retain exactly the nonempty strata. A stratum
is already locally closed and records each usable pivot, so a second choice
of a covering refinement is unnecessary.
-/

namespace SHIGURE.RepairCharts

open PrimeSpectrum Topology

variable {R : Type*} [CommRing R] (Z : Set R)

/-- The pattern of vanishing at a prime, restricted to the regular
functions under consideration. -/
def pattern (t : PrimeSpectrum R) : Set Z := {x | x.val ∈ t.asIdeal}

/-- Theorem 21.12, the parts of the partition are the realized patterns. -/
def parts : Set (Set (PrimeSpectrum R)) := (Setoid.ker (pattern Z)).classes

/-- Every point belongs to exactly one part and no part is empty. -/
theorem parts_partition : Setoid.IsPartition (parts Z) := Setoid.isPartition_classes _

/-- Only finitely many parts occur when the regular functions form a finite set. -/
theorem parts_finite (hZ : Z.Finite) : (parts Z).Finite :=
  letI : Finite Z := hZ
  Setoid.finite_classes_ker _

/-- Two points give the same pattern precisely when each specified regular
function vanishes at one point exactly when it vanishes at the other. -/
theorem pattern_eq_iff (t u : PrimeSpectrum R) :
    pattern Z t = pattern Z u ↔ ∀ x ∈ Z, x ∈ t.asIdeal ↔ x ∈ u.asIdeal := by
  constructor
  · intro h x hx
    exact Set.ext_iff.mp h ⟨x, hx⟩
  · intro h
    exact Set.ext fun x => h x.val x.property

/-- Description of the chart at a point by principal opens and
determinantal equations on its base ring. -/
theorem part_eq (t : PrimeSpectrum R) :
    {u | (Setoid.ker (pattern Z)) u t} =
      (⋂ x ∈ Z \ (t.asIdeal : Set R), (basicOpen x : Set (PrimeSpectrum R))) ∩
      ⋂ x ∈ Z ∩ (t.asIdeal : Set R), (basicOpen x : Set (PrimeSpectrum R))ᶜ := by
  ext u
  change pattern Z u = pattern Z t ↔ _
  rw [pattern_eq_iff]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, mem_basicOpen,
    Set.mem_diff, SetLike.mem_coe, not_not]
  constructor
  · intro h
    exact ⟨fun x hx he => hx.2 ((h x hx.1).mp he), fun x hx => (h x hx.1).mpr hx.2⟩
  · rintro ⟨hn, hz⟩ x hx
    exact ⟨fun hu => Classical.byContradiction fun ht => hn x ⟨hx, ht⟩ hu, fun ht => hz x ⟨hx, ht⟩⟩

/-- Theorem 21.12, each part is constructible as a finite intersection
of principal opens and their complements. -/
theorem parts_constructible (hZ : Z.Finite) {C : Set (PrimeSpectrum R)} (hc : C ∈ parts Z) :
    IsConstructible C := by
  obtain ⟨t, rfl⟩ := hc
  rw [part_eq]
  exact (IsConstructible.biInter (hZ.subset Set.diff_subset)
    (fun _ _ => isConstructible_basicOpen)).inter
      (IsConstructible.biInter (hZ.subset Set.inter_subset_left)
        (fun _ _ => isConstructible_basicOpen.compl))

/-- Proposition 21.13, these same parts are locally closed charts. -/
theorem parts_locallyClosed (hZ : Z.Finite) {C : Set (PrimeSpectrum R)} (hc : C ∈ parts Z) :
    IsLocallyClosed C := by
  obtain ⟨t, rfl⟩ := hc
  rw [part_eq]
  exact ⟨_, _, (hZ.subset Set.diff_subset).isOpen_biInter fun _ _ => isOpen_basicOpen,
    isClosed_biInter fun _ _ => isOpen_basicOpen.isClosed_compl, rfl⟩

/-- A second point in a part satisfies all the chart conditions attached
to the first point. -/
theorem parts_realizes {C : Set (PrimeSpectrum R)} (hc : C ∈ parts Z)
    {t u : PrimeSpectrum R} (ht : t ∈ C) (hu : u ∈ C) :
    Realizes Z t (algebraMap R u.asIdeal.ResidueField) :=
  Realizes.residue ((pattern_eq_iff Z t u).mp
    (Setoid.rel_iff_exists_classes (r := Setoid.ker (pattern Z)) |>.mpr ⟨C, hc, ht, hu⟩))

end SHIGURE.RepairCharts
