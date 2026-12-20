import Formal.SHIGURE.Part5.Transport.SectionLift
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Lifts

/-! # Pointwise lift choices and homomorphic sections

## Implementation notes

First compare a choice in every solution fiber with a section of the
restricted homomorphism. The only extra equation for a coherent choice is
preservation of the composite change. It forces the unit equation by
cancellation. Neither surjectivity nor the uniqueness of a lift is a premise.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.Lifts

open SHIGURE.Transport.Lifting

variable {G Q : Type*} [Group G] [Group Q]
  {r : G →* Q} {Γ : Subgroup G} {Δ : Subgroup Q}

/-- A pointwise choice in the family of Construction 20.5. -/
abbrev Choice (r : G →* Q) (Γ : Subgroup G) (Δ : Subgroup Q) :=
  ∀ δ : Δ, Solution r Γ δ

/-- Forget only the identifications of a choice. -/
def change (s : Choice r Γ Δ) (δ : Δ) : Γ := (lifts r Γ δ (s δ)).val

/-- Coherence requires the lift chosen for a composite to be the composite
of the chosen changes. -/
def Coherent (s : Choice r Γ Δ) : Prop :=
  ∀ x y : Δ, change s (x * y) = change s x * change s y

/-- The unit law is forced already by composition. -/
theorem Coherent.one {s : Choice r Γ Δ} (hs : Coherent s) : change s 1 = 1 := by
  have h := hs 1 1
  rw [one_mul] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

/-- A choice is determined by its Γ-valued changes. -/
theorem choice_ext {s t : Choice r Γ Δ} (h : ∀ δ, change s δ = change t δ) :
    s = t := by
  funext δ
  exact (lifts r Γ δ).injective (Subtype.ext (h δ))

variable (h : Γ.map r ≤ Δ)

/-- Each chosen change projects to the given visible change. -/
theorem change_rightInverse (s : Choice r Γ Δ) :
    Function.RightInverse (change s) (restricted r Γ Δ h) :=
  fun δ => Subtype.ext ((restricted_apply r Γ Δ h _).trans (lifts r Γ δ (s δ)).property)

/-- A right inverse gives a choice with the corresponding endpoint mark. -/
def chooseFrom (s : Δ → Γ) (hs : Function.RightInverse s (restricted r Γ Δ h)) :
    Choice r Γ Δ :=
  fun δ => (lifts r Γ δ).symm ⟨s δ, (restricted_apply r Γ Δ h _).symm.trans
    (congrArg Subtype.val (hs δ))⟩

include h in
/-- Pointwise choices exist exactly when the compatible changes cover Δ. -/
theorem choices_iff : Nonempty (Choice r Γ Δ) ↔ Γ.map r = Δ := by
  rw [← restricted_surjective_iff_map_eq r Γ Δ h]
  constructor
  · rintro ⟨s⟩
    exact (change_rightInverse h s).surjective
  · intro H
    obtain ⟨s, hs⟩ := H.hasRightInverse
    exact ⟨chooseFrom h s hs⟩

/-- A group homomorphic section of the actual restricted map. -/
abbrev HomSection := {σ : Δ →* Γ // (restricted r Γ Δ h).comp σ = MonoidHom.id Δ}

/-- Coherent choices of solutions correspond bijectively to group sections.
Both maps retain the chosen lift over each individual visible change. -/
def sections : {s : Choice r Γ Δ // Coherent s} ≃ HomSection h where
  toFun s := ⟨{ toFun := change s.val
                map_one' := s.property.one
                map_mul' := s.property },
    MonoidHom.ext (change_rightInverse h s.val)⟩
  invFun σ :=
    ⟨chooseFrom h σ.val (fun δ => DFunLike.congr_fun σ.property δ),
      fun x y => map_mul σ.val x y⟩
  left_inv _ := Subtype.ext (choice_ext (fun _ => rfl))
  right_inv _ := Subtype.ext (MonoidHom.ext fun _ => rfl)

/-- In particular, the full composition condition has exactly the group
section obstruction from Chapter 15. -/
theorem coherent_iff :
    (∃ s : Choice r Γ Δ, Coherent s) ↔
      ∃ σ : Δ →* Γ, (restricted r Γ Δ h).comp σ = MonoidHom.id Δ := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨(sections h ⟨s, hs⟩).val, (sections h ⟨s, hs⟩).property⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨((sections h).symm ⟨σ, hσ⟩).val, ((sections h).symm ⟨σ, hσ⟩).property⟩

end SHIGURE.SolutionFamily.Lifts
