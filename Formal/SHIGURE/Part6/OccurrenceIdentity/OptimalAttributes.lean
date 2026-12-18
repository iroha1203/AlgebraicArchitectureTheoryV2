import Formal.SHIGURE.Part6.OccurrenceIdentity.FiberCardinality

/-! # Simultaneous realization for a fixed family (Theorems 17.10 and 17.11)

## Implementation notes

The evaluation-only problem picks the intersection with context agreement.
The sound problem takes a single family as input and retains that family
exactly. Both constructions use the same single-sort cardinal bound. This
does not combine minima computed from different sound families.
-/

namespace SHIGURE.Occurrence

open Cardinal
universe u

variable {σ : Signature.{u}} {E W U : σ.SortType → Type u}
  {V : Vocabulary (σ := σ) E} {P : System (σ := σ) E}
  {p : ∀ s, E s → W s} {a : ∀ s, E s → U s} {θ : ∀ s, Setoid (E s)}

/-- Theorem 17.10, every separating attribute has at least the stated size. -/
theorem Vocabulary.Separates.lower (h : V.Separates P p a) (s) :
    capacity (p s) (V.agreement s) ≤ #(U s) :=
  capacity_le _ _ (a s) (h.2 s)

/-- Theorem 17.10, simultaneous attainment of (17.5) with the exact joint kernels. -/
theorem separating_minimum
    (h : P.Extends (fun s => Setoid.ker (p s) ⊓ V.agreement s)) :
    ∃ (R : σ.SortType → Type u) (b : ∀ s, E s → R s),
      V.Separates P p b ∧ products p b = (fun s => Setoid.ker (p s) ⊓ V.agreement s) ∧
      (∀ s, #(R s) = capacity (p s) (V.agreement s)) ∧
      ∀ (U : σ.SortType → Type u) (a : ∀ s, E s → U s),
        V.Separates P p a → ∀ s, #(R s) ≤ #(U s) := by
  let b := fun s => attributeCode (p s) (V.agreement s)
  have eq : products p b = (fun s => Setoid.ker (p s) ⊓ V.agreement s) :=
    funext fun s => joint_attributeCode _ _
  refine ⟨_, b, ?_, eq, fun _ => mk_out _, fun _ _ ha s => ?_⟩
  · rw [Vocabulary.separates_iff]
    rw [eq]
    exact ⟨h, fun _ => inf_le_right⟩
  · rw [mk_out]
    exact ha.lower s

/-- Theorem 17.11, any representation of the chosen family has this lower bound. -/
theorem realized_lower (h : products p a = θ) (s) :
    capacity (p s) (θ s) ≤ #(U s) :=
  capacity_le _ _ (a s) (le_of_eq (congrFun h s))

/-- Theorem 17.11, simultaneous attainment for a fixed sound family preserving p.
The other two inclusions of (17.6) already follow from soundness. -/
theorem sound_minimum (h : V.Sound P θ) (hp : θ ≤ fun s => Setoid.ker (p s)) :
    ∃ (R : σ.SortType → Type u) (b : ∀ s, E s → R s),
      V.SoundProduct P p b ∧ products p b = θ ∧
      (∀ s, #(R s) = capacity (p s) (θ s)) ∧
      ∀ (U : σ.SortType → Type u) (a : ∀ s, E s → U s),
        products p a = θ → ∀ s, #(R s) ≤ #(U s) := by
  let b := fun s => attributeCode (p s) (θ s)
  have eq : products p b = θ := funext fun s => joint_attributeCode_eq _ _ (hp s)
  refine ⟨_, b, ?_, eq, fun _ => mk_out _, fun _ _ ha s => ?_⟩
  · rw [Vocabulary.soundProduct_iff]
    rwa [eq]
  · rw [mk_out]
    exact realized_lower ha s

/-- Theorem 17.11, exact characterization of the families realized by sound products. -/
theorem soundProduct_iff_realizable :
    (V.Sound P θ ∧ θ ≤ fun s => Setoid.ker (p s)) ↔
    ∃ (R : σ.SortType → Type u) (b : ∀ s, E s → R s), V.SoundProduct P p b ∧ products p b = θ := by
  constructor
  · rintro ⟨h, hp⟩
    obtain ⟨R, b, hb, eq, _⟩ := sound_minimum h hp
    exact ⟨R, b, hb, eq⟩
  · rintro ⟨_, _, h, rfl⟩
    exact ⟨h, fun s _ _ e => (h.bounds.2 s e).1⟩

end SHIGURE.Occurrence
