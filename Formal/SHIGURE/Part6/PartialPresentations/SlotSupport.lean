import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion
import Mathlib.Data.Set.Lattice

/-! # Observing the output of a completion (Theorem 18.12)

## Implementation notes

Slot values keep their dependent types. The comparison of two completions
only involves values of the same slot. Neither a finite set of slots nor a
representation of the output by slot values is assumed. A transversal is
defined independently of the presentation so it can also be used for (19.7).
-/

namespace SHIGURE.Observation

universe u v
variable {σ : Signature.{u}} {F : Frame σ} {P : Presentation F} {Z : Type v}

/-- A transversal meets every member, even when the family contains the empty set. -/
def Hits {ι : Type u} (edges : Set (Set ι)) (J : Set ι) : Prop :=
  ∀ e ∈ edges, (e ∩ J).Nonempty

/-- The pointwise form of the transversal test. -/
theorem hits_iff {ι : Type u} (edges : Set (Set ι)) (J : Set ι) :
    Hits edges J ↔ ∀ e ∈ edges, ∃ i ∈ e, i ∈ J := Iff.rfl

/-- The observation on a chosen set of slots. -/
def observe (J : Set F.Slot) (a : ↥P.Comp) : (i : J) → F.Value i.val :=
  fun i => a.val.slot i.val

/-- Equality of observations means equality at every chosen slot. -/
theorem observe_eq_iff (J : Set F.Slot) (a b : ↥P.Comp) :
    observe J a = observe J b ↔ ∀ i ∈ J, a.val.slot i = b.val.slot i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h _ i.property⟩

/-- The output is constant on each fiber of the observation. -/
def Sufficient (p : ↥P.Comp → Z) (J : Set F.Slot) : Prop :=
  ∀ a b, observe J a = observe J b → p a = p b

/-- The pairwise test of Theorem 18.12, without observation subtypes. -/
theorem sufficient_iff (p : ↥P.Comp → Z) (J : Set F.Slot) :
    Sufficient p J ↔ ∀ a b, (∀ i ∈ J, a.val.slot i = b.val.slot i) → p a = p b := by
  simp only [Sufficient, observe_eq_iff]

/-- The family in (18.4), indexed only by pairs with distinct outputs. -/
def differences (p : ↥P.Comp → Z) : Set (Set F.Slot) :=
  {e | ∃ a b, p a ≠ p b ∧ e = {i | a.val.slot i ≠ b.val.slot i}}

/-- Recover the two completions witnessing a disagreement set. -/
theorem mem_differences (p : ↥P.Comp → Z) (e : Set F.Slot) :
    e ∈ differences p ↔ ∃ a b, p a ≠ p b ∧ e = {i | a.val.slot i ≠ b.val.slot i} := Iff.rfl

end SHIGURE.Observation
