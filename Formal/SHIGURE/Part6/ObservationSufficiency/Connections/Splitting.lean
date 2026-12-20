import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Section
import Mathlib.CategoryTheory.SingleObj

/-! # Composition of visible changes as a functorial lifting problem

## Implementation notes

The composition convention for the groupoid of one object is reversed
multiplication. Using mathlib's `SingleObj.mapHom` gives a section on this
groupoid with exactly the chosen action on every arrow, and the condition on
the composite functor holds strictly.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.Lifts

open CategoryTheory SHIGURE.Transport.Lifting

variable {G Q : Type*} [Group G] [Group Q]
  {r : G →* Q} {Γ : Subgroup G} {Δ : Subgroup Q}
  (h : Γ.map r ≤ Δ)

/-- A section over all visible arrows, with the ordinary categorical
identity and composition laws. -/
abbrev FunctorSection := {F : SingleObj Δ ⥤ SingleObj Γ //
  F ⋙ (restricted r Γ Δ h).toFunctor = 𝟭 (SingleObj Δ)}

/-- The group section equation is the section equation of one-object
groupoids, including arbitrary noncommutative changes. -/
def functorSections : HomSection h ≃ FunctorSection h :=
  (SingleObj.mapHom Δ Γ).subtypeEquiv fun σ => by
    change (restricted r Γ Δ h).comp σ = MonoidHom.id Δ ↔
      SingleObj.mapHom Δ Γ σ ⋙ SingleObj.mapHom Γ Δ (restricted r Γ Δ h) = 𝟭 _
    rw [← SingleObj.mapHom_comp, ← SingleObj.mapHom_id, Equiv.apply_eq_iff_eq]

/-- The choices preserving composition, as actual functorial sections. -/
def functorial : {s : Choice r Γ Δ // Coherent s} ≃ FunctorSection h :=
  (sections h).trans (functorSections h)

/-- On each arrow one gets back the very change in the chosen solution. -/
theorem functorial_map (s : {s : Choice r Γ Δ // Coherent s}) (δ : Δ) :
    (functorial h s).val.map (SingleObj.toEnd Δ δ) =
      SingleObj.toEnd Γ (change s.val δ) := rfl

/-- Conversely a functorial section induces the lifts by reading its arrows. -/
theorem functorial_symm_change (F : FunctorSection h) (δ : Δ) :
    change ((functorial h).symm F).val δ = F.val.map (SingleObj.toEnd Δ δ) := rfl

end SHIGURE.SolutionFamily.Lifts
