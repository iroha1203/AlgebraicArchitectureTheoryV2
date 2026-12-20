import Formal.SHIGURE.Part6.RepairObservation.Charts.Cover
import Formal.SHIGURE.Part6.RepairObservation.Strata.Joint

/-! # The actual profiles on an overlapping cover of determinantal charts

## Implementation notes

The disjoint partition distinguishes the zero patterns of all minors.
On a chart we only retain the chosen pivots and the equations one degree
higher. The rank comparison therefore proves constancy even across two
different parts which meet the same chart. We use the actual observations
of the primitive network on each residue field.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data

open RepairCharts Topology
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R I N A Ω J : Type*} {D : J → Type*} [CommRing R]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  [Fintype (Edge V)] [DecidableEq (Edge V)]
  (M : Data R I N A Ω K) (B : Layout K) (row : ∀ j, D j → Ω)
  [∀ S : Set B.Candidate, Fintype ↥(enabled B S)]
  [Finite J] [∀ j, Finite (D j)] [Fintype K.F] [Fintype (Rows I A B)]

local notation "families" => combined (H := Columns A B) (M.equations B) row

/-- Each part lies in one of finitely many chosen charts, on each of
which all scopes have constant input states, sufficiency tests and costs.
The chosen charts themselves need not form a partition. -/
theorem chosen_profiles :
    (chosenCover families).Finite ∧
    (∀ C ∈ M.common B row, ∃ X ∈ chosenCover families, C ⊆ X) ∧
    ∀ X ∈ chosenCover families, IsLocallyClosed X ∧ IsConstructible X ∧
      ∀ u ∈ X, ∀ v ∈ X, ∀ S, M.profileAt B row u S = M.profileAt B row v S := by
  letI : ∀ z : Set B.Candidate × Set J, Fintype (Equations.Coordinates D z.2) :=
    fun _ => Fintype.ofFinite _
  refine ⟨chosenCover_finite _, ?_, ?_⟩
  · intro C hc
    obtain ⟨t, rfl⟩ := hc
    let p := fun z => Classical.choice ((families z).exists_pivots t)
    exact ⟨_, ⟨t, p, rfl⟩, part_subset_chart families p ⟨t, rfl⟩ rfl⟩
  · intro X hX
    obtain ⟨hl, hc, eq⟩ := chosenCover_spec _ hX
    refine ⟨hl, hc, ?_⟩
    intro u hu v hv S
    rw [M.profileAt_eq, M.profileAt_eq]
    exact same_profile (H := Columns A B) (M.equations B) row u v S
      (fun s => eq u hu v hv (S, s))

end SHIGURE.Ariadne.Regular.Data
