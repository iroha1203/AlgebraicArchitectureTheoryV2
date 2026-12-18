import Formal.SHIGURE.Part6.PartialPresentations.BoundedFormula

/-! # Agreement of Laws with covered inputs and witnesses (Theorem 18.16)

## Implementation notes

Each input position has its own range. Both sides of a sequent
carry independent existential restrictions.
This makes the coverage hypothesis independent of which assignments
satisfy the antecedent. Bounds apply to every existential in the Part 1
syntax, including auxiliary variables introduced by expanding term
abbreviations such as `Formula.termEq`.
-/

namespace SHIGURE.Observation

universe u
variable {σ : Signature.{u}} {A B : Structure σ} {fixed : Set σ.SortType}

/-- Restrict the context product and the two formulas of a Part 1 Law. -/
def boundedLaw (A : Structure σ) (law : Law σ)
    (U : ∀ {s}, Var law.context s → Set (A.carrier s))
    (a : Bounds A law.input) (b : Bounds A law.conclusion) : Prop :=
  ∀ γ : Assignment A.carrier law.context,
    (∀ {s} (i : Var law.context s), γ i ∈ U i) →
      bounded A law.input a γ → bounded A law.conclusion b γ

/-- With all ranges unrestricted the original Law is recovered. -/
theorem boundedLaw_all (A : Structure σ) (law : Law σ) :
    boundedLaw A law (fun _ => Set.univ) (allBounds A _) (allBounds A _) ↔ law.Holds A := by
  simp only [boundedLaw, bounded_all, Law.holds_iff, Set.mem_univ, implies_true, true_implies]

/-- Theorem 18.16. Covered products and covered existential ranges make the
restricted Law equivalent in the two structures, including empty inputs. -/
theorem FullEmbedding.boundedLaw_iff (e : FullEmbedding fixed A B) (law : Law σ)
    (U : ∀ {s}, Var law.context s → Set (A.carrier s))
    (V : ∀ {s}, Var law.context s → Set (B.carrier s))
    (h : ∀ {s} (i : Var law.context s), e.Covered (U i) (V i))
    {a : Bounds A law.input} {b : Bounds A law.conclusion}
    {c : Bounds B law.input} {d : Bounds B law.conclusion}
    (hi : e.Covers law.input a c) (hc : e.Covers law.conclusion b d) :
    boundedLaw A law U a b ↔ boundedLaw B law V c d := by
  constructor
  · intro ha δ hδ ht
    obtain ⟨γ, hγ, rfl⟩ := (e.product_image_eq U V h).symm.subset hδ
    exact (e.bounded_iff _ _ _ hc γ).mp (ha γ hγ ((e.bounded_iff _ _ _ hi γ).mpr ht))
  · intro hb γ hγ ht
    exact (e.bounded_iff _ _ _ hc γ).mpr (hb _ (fun i => ((h i).mem_iff _).mp (hγ i))
      ((e.bounded_iff _ _ _ hi γ).mp ht))

end SHIGURE.Observation
