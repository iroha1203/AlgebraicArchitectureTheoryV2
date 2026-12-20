import Formal.SHIGURE.Part6.RepairObservation.Charts.Selections
import Formal.SHIGURE.Part6.RepairObservation.Charts.Solve

/-! # Regular inputs and solvable reference inputs

## Implementation notes

A chart specifies the nonzero minors explicitly. Existence of such a tuple
follows from the rank theorem, and each formula takes this tuple as data.
The consistency conditions refer to a residue field. The chart imposes the
corresponding augmented equations on the ring, so the resulting solutions
hold over the whole chart and after further scalar extension.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]

/-- A residue solution forces the augmented higher equations on every
realization of the common chart, giving a regular particular solution. -/
theorem regular_solution [Fintype I] [Fintype N] [DecidableEq N]
    (A : Matrix I N R) (b : I → R) (t : PrimeSpectrum R) (φ : R →+* S)
    (p : Pivot I N (fiber A t).rank) (hp : p.Valid (fiber A t))
    (q : Pivot I (N ⊕ Unit) (fiber (augment A b) t).rank)
    (hq : q.Valid (fiber (augment A b) t))
    (h : Realizes (p.conditions A ∪ q.conditions (augment A b)) t φ)
    (ok : ∃ x, fiber A t *ᵥ x = algebraMap R t.asIdeal.ResidueField ∘ b) :
    A.map φ *ᵥ p.solve (A.map φ) (φ ∘ b) = φ ∘ b := by
  have hr : (fiber (augment A b) t).rank = (fiber A t).rank := by
    rw [fiber, map_augment]
    exact ((solvable_iff_rank _ _).mp ok).symm
  have hv := ((pivot_iff hq).mp h.right).higher
  rw [map_augment, hr] at hv
  exact p.solve_augmented _ _ ((pivot_iff hp).mp h.left).unit hv

namespace Equations

variable (E : Equations R I N P H J) (t : PrimeSpectrum R)
  [Fintype N] [Fintype H]

namespace Pivots

variable {E t} (p : E.Pivots t) (φ : R →+* S) [DecidableEq N]

/-- The regular known input, whenever the input fiber is nonempty. -/
def known : N → S := p.input.solve (E.map φ).L (E.map φ).s

/-- A nonempty fiber in the rank part yields an actual input on the chart. -/
theorem known_spec [Fintype I] (h : Realizes p.conditions t φ)
    (ok : ∃ v, (E.atPoint t).L *ᵥ v = (E.atPoint t).s) :
    (E.map φ).L *ᵥ p.known φ = (E.map φ).s :=
  regular_solution E.L E.s t φ p.input p.input_valid p.inputAug p.inputAug_valid h.left.left ok

variable [DecidableEq H]

/-- The regular reference input together with its correction. -/
def reference : N ⊕ H → S := p.joint.solve (E.map φ).M (E.map φ).c

/-- A simultaneous solution on the residue fiber yields both components
of the regular solution over the chart, with the original right hand side. -/
theorem reference_spec [Fintype I] [Fintype P] (h : Realizes p.conditions t φ)
    (ok : ∃ v d, (E.atPoint t).L *ᵥ v = (E.atPoint t).s ∧
      (E.atPoint t).D *ᵥ d = (E.atPoint t).b + (E.atPoint t).B *ᵥ v) :
    (E.map φ).L *ᵥ (p.reference φ ∘ Sum.inl) = (E.map φ).s ∧
      (E.map φ).D *ᵥ (p.reference φ ∘ Sum.inr) =
        (E.map φ).b + (E.map φ).B *ᵥ (p.reference φ ∘ Sum.inl) := by
  have he : ∃ x, fiber E.M t *ᵥ x = algebraMap R t.asIdeal.ResidueField ∘ E.c := by
    rw [fiber, map_M, map_c]
    exact (E.atPoint t).simultaneous_iff.mp ok
  have e := regular_solution E.M E.c t φ p.joint p.joint_valid p.jointAug p.jointAug_valid
    h.left.right he
  rw [map_M, map_c] at e
  exact ((E.map φ).M_eq _).mp e

end Pivots

end Equations

end SHIGURE.RepairCharts
