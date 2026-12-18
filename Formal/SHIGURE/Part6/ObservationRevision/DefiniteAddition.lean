import Formal.SHIGURE.Part6.ObservationRevision.Revision
import Formal.SHIGURE.Part6.PartialPresentations.Conditional
import Mathlib.Data.Set.Image

/-! # Preservation of definite values under additions (Proposition 19.2)

## Implementation notes

Supervaluation restricts along any inclusion with nonempty source. Equation
(19.1) supplies the inclusion for additions. Outputs as in Theorem 18.12
need only be defined on the original completion family, so we restrict by
composition with its subtype inclusion. A singleton range records both the
value and its attainment, excluding vacuous agreement on an empty family.
For a conditional Law we first preserve applicability, then identify the
applicable families with the full families when application is certain.
-/

namespace SHIGURE.Observation

universe u z

/-- The restriction step in Proposition 19.2 for the supervaluation of (18.2).
Every remaining witness agrees with the old definite answer. -/
theorem value_of_subset {W : Type u} (S T : Set W) (P : W → Prop) (v : Truth)
    (hv : v ≠ .unknown) (h : T ⊆ S) (hne : T.Nonempty) (he : value S P = some v) :
    value T P = some v :=
  value_of_allows hne hv fun _ hw => value_allows (h hw) he

namespace Presentation.Adds

variable {σ : Signature.{u}} {F : Frame σ} {P Q : Presentation F}

/-- Proposition 19.2 for a formula at a fixed assignment, with either definite
truth value and a nonempty family after the addition. -/
theorem formula_value (h : P.Adds Q) (hne : Q.Comp.Nonempty) {Γ : List σ.SortType}
    (φ : Formula σ Γ) (γ : Assignment F.carrier Γ) {v : Truth} (hv : v ≠ .unknown)
    (he : value P.Comp (fun w => φ.Holds w.model γ) = some v) :
    value Q.Comp (fun w => φ.Holds w.model γ) = some v :=
  value_of_subset P.Comp Q.Comp (fun w => φ.Holds w.model γ) v hv h.subset hne he

/-- Proposition 19.2 for any output of Theorem 18.12. Nonemptiness after the
addition ensures that the same unique value is still attained. -/
theorem output_range (h : P.Adds Q) (hne : Q.Comp.Nonempty) {Z : Type z}
    (p : ↥P.Comp → Z) {a : Z} (hp : Set.range p = {a}) :
    Set.range (p ∘ Set.inclusion h.subset) = {a} := by
  have : Nonempty ↥Q.Comp := hne.to_subtype
  have : Nonempty ↥P.Comp := (hne.mono h.subset).to_subtype
  exact Set.range_eq_singleton fun w => Set.range_eq_singleton_iff.mp hp (Set.inclusion h.subset w)

/-- Proposition 19.2 for the antecedent of a Law. Both certain application and
certain inapplicability persist when at least one completion survives. -/
theorem applicability_eq (h : P.Adds Q) (hne : Q.Comp.Nonempty)
    (law : Law σ) (γ : Assignment F.carrier law.context) {v : Truth} (hv : v ≠ .unknown)
    (ha : P.applicability law γ = some v) : Q.applicability law γ = some v :=
  h.formula_value hne law.input γ hv ha

/-- Proposition 19.2 for a certainly applicable Law with a definite conclusion.
The original family is nonempty by (19.1) and the surviving completion. -/
theorem conclusionValue_eq (h : P.Adds Q) (hne : Q.Comp.Nonempty)
    (law : Law σ) (γ : Assignment F.carrier law.context)
    (ha : P.applicability law γ = some .yes) {v : Truth} (hv : v ≠ .unknown)
    (hc : P.conclusionValue law γ = some v) : Q.conclusionValue law γ = some v := by
  have ha' := h.applicability_eq hne law γ (by decide : Truth.yes ≠ .unknown) ha
  rw [P.conclusionValue_of_applicability_yes law γ (hne.mono h.subset) ha] at hc
  rw [Q.conclusionValue_of_applicability_yes law γ hne ha']
  exact h.formula_value hne law.conclusion γ hv hc

end Presentation.Adds
end SHIGURE.Observation
