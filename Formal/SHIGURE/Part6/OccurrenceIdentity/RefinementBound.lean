import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-! # Counting strict refinements in Proposition 17.8

The disjoint union of the quotients counts the blocks of all sorts together.
Every strict refinement increases this count, which cannot exceed the number
of occurrences. Only the proof counts quotients. The bound itself uses the
given finite enumerations of the sorts and their occurrences.
-/

namespace SHIGURE.Occurrence

universe u v

variable {S : Type u} {E : S → Type v} [Fintype S] [∀ s, Fintype (E s)]

open scoped Classical

/-- Counting lemma for Proposition 17.8. A strict refinement of the finite
partitions induces a surjection on blocks that identifies two distinct blocks. -/
private theorem block_count_lt_of_strict_refinement
    (P Q : ∀ s, Setoid (E s)) (h : ∀ s x y, (Q s).r x y → (P s).r x y)
    (strict : ¬ ∀ s x y, (P s).r x y → (Q s).r x y) :
    Fintype.card (Σ s, Quotient (P s)) < Fintype.card (Σ s, Quotient (Q s)) := by
  let f (s : S) : Quotient (Q s) → Quotient (P s) :=
    Quotient.lift (Quotient.mk (P s)) fun x y hxy => Quotient.sound (h s x y hxy)
  apply Fintype.card_lt_of_surjective_not_injective (Sigma.map id f)
  · apply Function.surjective_id.sigma_map
    intro s q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk (Q s) x, rfl⟩
  · intro hinj
    apply strict
    intro s x y hxy
    apply Quotient.exact
    apply hinj.of_sigma_map s
    exact Quotient.sound hxy

/-- Stopping bound for Proposition 17.8. For any sequence of partitions
refining the previous one, some step up to the number of occurrences
leaves all blocks unchanged, including when there are no occurrences. -/
theorem exists_stable_refinement (R : ℕ → ∀ s, Setoid (E s))
    (h : ∀ n s x y, (R (n + 1) s).r x y → (R n s).r x y) :
    ∃ n ≤ Fintype.card (Σ s, E s), ∀ s x y, (R n s).r x y → (R (n + 1) s).r x y := by
  let N := Fintype.card (Σ s, E s)
  let blocks (n : ℕ) := Fintype.card (Σ s, Quotient (R n s))
  have upper (n : ℕ) : blocks n ≤ N := by
    apply Fintype.card_le_of_surjective (Sigma.map id fun s => Quotient.mk (R n s))
    exact Function.surjective_id.sigma_map fun _ => Quotient.exists_rep
  by_contra hnone
  have lower (n : ℕ) (hn : n ≤ N + 1) : n ≤ blocks n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hle := Nat.le_of_succ_le_succ hn
      have grow : blocks n < blocks (n + 1) :=
        block_count_lt_of_strict_refinement _ _ (h n) fun stable => hnone ⟨n, hle, stable⟩
      exact Nat.lt_of_le_of_lt (ih (Nat.le_succ_of_le hle)) grow
  exact Nat.not_succ_le_self N ((lower (N + 1) le_rfl).trans (upper _))

end SHIGURE.Occurrence
