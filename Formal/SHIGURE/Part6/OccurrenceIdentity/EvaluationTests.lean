import Formal.SHIGURE.Part6.OccurrenceIdentity.ContextEquivalence
import Formal.SHIGURE.Part6.OccurrenceIdentity.FiniteCandidates

/-! # Witnesses for the evaluation checks of Proposition 17.8

## Implementation notes

Separate failures of saturation, of constancy on classes, and of evaluation
of prescribed syntax. The third kind can occur even for the equality quotient.
Indexing by the vocabulary keeps the tested subset or reading with its input
positions. A failed test thus records which condition failed.
-/

namespace SHIGURE.Occurrence

universe u

variable {σ : Signature.{u}} {E : σ.SortType → Type u}

/-- An individual comparison from conditions 2 and 3 of Definition 17.4. -/
inductive Test (V : Vocabulary (σ := σ) E) where
  | subset (Γ) (Q : Set (Assignment E Γ)) (hq : Q ∈ V.subsets Γ) (x y : Assignment E Γ)
  | reading (s) (c : Reading E s) (hc : c ∈ V.uses s) (x y : E s)
  | syntaxEval (s) (c : Reading E s) (hc : c ∈ V.uses s) (x : E s)

namespace Test

variable {V : Vocabulary (σ := σ) E} (θ : ∀ s, Setoid (E s))

/-- Comparison at the named inputs, including the specified quotient evaluator if present. -/
def Passes : Test V → Prop
  | .subset _ Q _ x y => Related θ x y → (x ∈ Q ↔ y ∈ Q)
  | .reading s c _ x y => (θ s).r x y → c.read x = c.read y
  | .syntaxEval s c _ x => ∀ f ∈ c.prescribed θ, c.read x = f (Quotient.mk (θ s) x)

/-- Descending a reading decides both its class comparisons and its prescribed comparisons. -/
theorem reading_iff {S : Type u} {E : S → Type u} {s : S} (c : Reading E s)
    (φ : ∀ i, Setoid (E i)) :
    c.Descends φ ↔
      (∀ x y, (φ s).r x y → c.read x = c.read y) ∧
      ∀ x f, f ∈ c.prescribed φ → c.read x = f (Quotient.mk (φ s) x) := by
  constructor
  · rintro ⟨f, h, k⟩
    refine ⟨fun x y hxy => ?_, fun x g hg => ?_⟩
    · rw [k, k, Quotient.sound hxy]
    · rw [h g hg, k]
  · rintro ⟨h, k⟩
    refine ⟨Quotient.lift c.read (fun {x y} => h x y), ?_, fun _ => rfl⟩
    intro g hg
    funext z
    induction z using Quotient.inductionOn with
    | _ x => exact (k x g hg).symm

/-- Exact correspondence between primitive tests and the quotient conditions. -/
theorem sound_iff (P : System (σ := σ) E) (W : Vocabulary (σ := σ) E) :
    W.Sound P θ ↔ (P.Extends θ ∧ P.Functional θ ∧ P.Separated θ) ∧
      ∀ t : Test W, Passes θ t := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rintro (⟨Γ, Q, hQ, x, y⟩ | ⟨s, c, hc, x, y⟩ | ⟨s, c, hc, x⟩)
    · obtain ⟨T, e⟩ := h.2.1 Γ Q hQ
      intro hxy
      rw [e]
      change project θ x ∈ T ↔ project θ y ∈ T
      rw [(project_eq_iff θ x y).mpr hxy]
    · exact ((reading_iff c θ).mp (h.2.2 s c hc)).1 x y
    · exact ((reading_iff c θ).mp (h.2.2 s c hc)).2 x
  · rintro ⟨h, k⟩
    refine ⟨h, ?_, ?_⟩
    · intro Γ Q hQ
      refine ⟨project θ '' Q, Set.ext fun x => ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩⟩
      rintro ⟨y, hy, e⟩
      exact (k (.subset Γ Q hQ y x) ((project_eq_iff θ y x).mp e)).mp hy
    · intro s c hc
      exact (reading_iff c θ).mpr
        ⟨fun x y => k (.reading s c hc x y), fun x => k (.syntaxEval s c hc x)⟩

end Test
end SHIGURE.Occurrence
