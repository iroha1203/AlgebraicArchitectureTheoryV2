import Formal.SHIGURE.Part6.RepairObservation.Strata.Network
import Formal.SHIGURE.Part6.RepairObservation.Strata.Partition

/-! # Theorem 21.12 for all scopes of a primitive family

## Implementation notes

The family on a point of the base is generated anew over its residue
field. Coefficient compatibility gives the equality with specialization
of the global matrices. Hence the finite determinantal partition works for
the original questions on that point, simultaneously at every permission
set, without singling out a reference input.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data

open Matrix Network RepairCharts Query Query.Decision
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R I N A Ω J : Type*} {D : J → Type*} [CommRing R]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  [Fintype (Edge V)] [DecidableEq (Edge V)]
  (M : Data R I N A Ω K) (B : Layout K) (row : ∀ j, D j → Ω)

open Topology

/-- Compute the profile on the original operations specialized to the point. -/
def profileAt (t : PrimeSpectrum R) (S : Set B.Candidate) [Fintype ↥(enabled B S)] : Profile J :=
  ((M.change (algebraMap R t.asIdeal.ResidueField)).equations B S).profile row

/-- The very same profile is obtained from the regular matrices (21.9). -/
theorem profileAt_eq (t : PrimeSpectrum R) (S : Set B.Candidate) [Fintype ↥(enabled B S)] :
    M.profileAt B row t S = ((M.equations B S).atPoint t).profile row := by
  rw [profileAt, M.equations_atPoint]

section Partition

variable [∀ S : Set B.Candidate, Fintype ↥(enabled B S)]

/-- Common partition from the minors for every permitted set of edges and
every subset of question names. -/
def common : Set (Set (PrimeSpectrum R)) :=
  strata (H := Columns A B) (M.equations B) row

variable [Finite J] [∀ j, Finite (D j)] [Fintype K.F] [Fintype (Rows I A B)]

/-- The three alternatives, the complete sufficiency answers for every set
of names and both adaptive counts are constant at each fixed scope within
one part of the common partition. -/
theorem common_spec :
    (M.common B row).Finite ∧ Setoid.IsPartition (M.common B row) ∧
      ∀ C ∈ M.common B row, IsConstructible C ∧ IsLocallyClosed C ∧
        ∀ t ∈ C, ∀ u ∈ C, ∀ S, M.profileAt B row t S = M.profileAt B row u S := by
  obtain ⟨hf, hp, hc⟩ := strata_spec (H := Columns A B) (M.equations B) row
  refine ⟨hf, hp, ?_⟩
  intro C hC
  obtain ⟨h₁, h₂, he⟩ := hc C hC
  refine ⟨h₁, h₂, ?_⟩
  intro t ht u hu S
  rw [M.profileAt_eq, M.profileAt_eq]
  exact (he t ht u hu S).1

end Partition

variable [Finite I] [Finite J] [∀ j, Finite (D j)]

/-- Theorem 21.12 for the finite cell data of Setting 21.11. Finiteness
of the fixed rows and enabled columns follows from the cells and the
specified finite free coordinates. This also applies over any commutative
coefficient ring, including nonreduced finite type bases. -/
theorem joint (finite : K.IsFinite) :
    letI : ∀ S : Set B.Candidate, Fintype ↥(enabled B S) := fun _ => Fintype.ofFinite _
    (M.common B row).Finite ∧ Setoid.IsPartition (M.common B row) ∧
      ∀ C ∈ M.common B row, IsConstructible C ∧ IsLocallyClosed C ∧
        ∀ t ∈ C, ∀ u ∈ C, ∀ S, M.profileAt B row t S = M.profileAt B row u S := by
  letI := finite.faces
  letI := finite.triples
  letI : Fintype K.F := Fintype.ofFinite _
  letI : Fintype (Rows I A B) := Fintype.ofFinite _
  letI : ∀ S : Set B.Candidate, Fintype ↥(enabled B S) := fun _ => Fintype.ofFinite _
  exact M.common_spec B row

end SHIGURE.Ariadne.Regular.Data
