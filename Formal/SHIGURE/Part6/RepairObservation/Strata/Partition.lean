import Formal.SHIGURE.Part6.RepairObservation.Strata.Counts

/-! # A common constructible partition for all optimal costs

## Implementation notes

Index the family by a scope and a set of names. Correction columns may
vary with the scope, and the number and types of the coordinates of the
answers may vary with the questions. The determinantal partition applies
to all these matrices together. Its invariant is the actual profile of the
question and correction problem at the residue field.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Topology

variable {I N P Ω J : Type*} {D : J → Type*}
  {R : Type*} [CommRing R] [Fintype N] [Fintype P]
  {S : Type*} {H : S → Type*} [∀ i, Fintype (H i)]
  (E : ∀ i, Equations R I N P (H i) Ω) (row : ∀ j, D j → Ω)

/-- All matrices required for one choice of scope and query set. -/
def combined (z : S × Set J) : Equations R I N P (H z.1) (Equations.Coordinates D z.2) :=
  (E z.1).bundle row z.2

/-- A single simultaneous refinement of the determinantal loci. -/
def strata : Set (Set (PrimeSpectrum R)) := partition (combined E row)

omit [Fintype P] in
/-- Equality of all rank tables implies equality of the actual profiles
across two arbitrary residue fields. -/
theorem same_profile (t u : PrimeSpectrum R) (i : S)
    (h : ∀ s, ((combined E row (i, s)).atPoint t).ranks =
      ((combined E row (i, s)).atPoint u).ranks) :
    ((E i).atPoint t).profile row = ((E i).atPoint u).profile row := by
  rw [Equations.profile_eq, Equations.profile_eq]
  exact congrArg Profile.ofRanks (funext h)

variable [Fintype I] [Finite S] [Finite J] [∀ j, Finite (D j)]

/-- Theorem 21.12. The partition is finite and constructible. It even has
locally closed parts. Each part fixes all eight ranks simultaneously for
every scope and query set and fixes the state, both sufficiency predicates
and the two adaptive optima of every scope. -/
theorem strata_spec :
    (strata E row).Finite ∧ Setoid.IsPartition (strata E row) ∧
      ∀ C ∈ strata E row, IsConstructible C ∧ IsLocallyClosed C ∧
        ∀ t ∈ C, ∀ u ∈ C, ∀ i,
          ((E i).atPoint t).profile row = ((E i).atPoint u).profile row ∧
          ∀ s, ((combined E row (i, s)).atPoint t).ranks =
            ((combined E row (i, s)).atPoint u).ranks := by
  letI : ∀ z : S × Set J, Fintype (Equations.Coordinates D z.2) :=
    fun _ => Fintype.ofFinite _
  obtain ⟨hf, hp, hc⟩ := partition_spec (combined E row)
  refine ⟨hf, hp, ?_⟩
  intro C hC
  obtain ⟨h₁, h₂, hr⟩ := hc C hC
  refine ⟨h₁, h₂, ?_⟩
  intro t ht u hu i
  have h := fun s => hr t ht u hu (i, s)
  exact ⟨same_profile E row t u i h, h⟩

end SHIGURE.RepairCharts
