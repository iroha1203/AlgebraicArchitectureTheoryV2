import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion

/-! # Quantifiers on a common candidate set (Definition 18.10)

## Implementation notes

The first argument of validity is an actual completion, including its
slot assignment. An ambient type for candidates allows the same validity
test to be restricted to different candidate sets, including the empty set.
The nonempty-fiber premise is explicit where it is used for uniqueness.
-/

namespace SHIGURE.Observation

universe u v
variable {σ : Signature.{u}} {F : Frame σ} {P : Presentation F} {Y : Type v}

/-- A common domain of candidates with validity varying over completions. -/
structure Problem (P : Presentation F) (Y : Type v) where
  /-- The common candidate set C in (18.3). -/
  candidates : Set Y
  /-- The validity relation on completions and ambient candidates. -/
  valid : ↥P.Comp → Y → Prop

namespace Problem

variable (L : Problem P Y)

/-- The set of solutions at one completion. -/
def solutions (w : ↥P.Comp) : Set Y := {c ∈ L.candidates | L.valid w c}

/-- Membership imposes both the common bound and local validity. -/
theorem mem_solutions (w c) : c ∈ L.solutions w ↔ c ∈ L.candidates ∧ L.valid w c := Iff.rfl

/-- E in (18.3), pointwise existence. -/
def Everywhere : Prop := ∀ w, (L.solutions w).Nonempty

/-- U in (18.3), pointwise uniqueness with existence. -/
def LocallyUnique : Prop := ∀ w, ∃! c, c ∈ L.solutions w

/-- G in (18.3), one and the same singleton at every completion. -/
def Global : Prop := ∃ c ∈ L.candidates, ∀ w, L.solutions w = {c}

/-- Q in (18.3), a singleton intersection, allowing extra local solutions. -/
def CommonUnique : Prop := ∃! c, c ∈ L.candidates ∧ ∀ w, L.valid w c

/-- Read E as quantified validity. -/
theorem everywhere_iff :
    L.Everywhere ↔ ∀ w, ∃ c ∈ L.candidates, L.valid w c := Iff.rfl

/-- Read U as unique existence in the fixed candidate set. -/
theorem locallyUnique_iff :
    L.LocallyUnique ↔ ∀ w, ∃! c, c ∈ L.candidates ∧ L.valid w c := Iff.rfl

/-- Read G as the biconditional in (18.3). -/
theorem global_iff :
    L.Global ↔ ∃ c ∈ L.candidates, ∀ w, ∀ d ∈ L.candidates, L.valid w d ↔ d = c := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun w d hd => ?_⟩
    have e : d ∈ L.solutions w ↔ d = c := by rw [h, Set.mem_singleton_iff]
    rw [mem_solutions, and_iff_right hd] at e
    exact e
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun w => Set.ext fun d => ?_⟩
    rw [mem_solutions, Set.mem_singleton_iff]
    exact ⟨fun e => (h w d e.1).mp e.2, by rintro rfl; exact ⟨hc, (h w d hc).mpr rfl⟩⟩

/-- Q bounds even the intersection over no completions by the candidate set. -/
theorem commonUnique_iff :
    L.CommonUnique ↔ ∃! c, c ∈ L.candidates ∧ ∀ w, L.valid w c := Iff.rfl

end Problem
end SHIGURE.Observation
