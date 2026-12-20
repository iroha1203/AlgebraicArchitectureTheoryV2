import Formal.SHIGURE.Part6.OverwritePareto.Choice.Validity

/-! # Enlarging a repair scope

## Implementation notes

Theorem 21.32 distinguishes preservation of successful answers from
preservation of failure. The scope-dependent law test may include
additional permission conditions. When only the bound on the overwritten
set changes, the law implication is the identity.
-/

namespace SHIGURE.Overwrite.Choice

universe u e v
variable {U : Type u} {E : Type e} [Preorder E] {V : E → Type v}
variable {law law' : ∀ k, U → V k → Prop} {s t : E}

/-- Theorem 21.32. An allowed successful choice stays valid as the scope grows. -/
theorem preserve_repair (st : s ≤ t)
    (keep : ∀ k, k ≤ s → ∀ x a, law k x a → law' k x a)
    {x : U} {r : Sigma V} (ok : valid law s x (some r)) :
    valid law' t x (some r) := by
  obtain ⟨k, a⟩ := r
  obtain ⟨hk, ha⟩ := valid_some.mp ok
  exact valid_some.mpr ⟨hk.trans st, keep k hk x a ha⟩

/-- Theorem 21.32. Enlarging the scope preserves all solvable inputs. -/
theorem solv_subset (st : s ≤ t)
    (keep : ∀ k, k ≤ s → ∀ x a, law k x a → law' k x a) :
    solv law s ⊆ solv law' t := by
  intro x hx
  obtain ⟨r, ok⟩ := solv_iff_some.mp hx
  exact solv_iff_some.mpr ⟨r, preserve_repair st keep ok⟩

/-- Theorem 21.32. With fixed laws and permissions, increasing the
available set alone suffices for monotonicity of solvability. -/
theorem solv_mono (law : ∀ k, U → V k → Prop) : Monotone (solv law) :=
  fun _ _ st => solv_subset st (fun _ _ _ _ h => h)

/-- Theorem 21.32. If all inputs were solvable, enlarging the scope
leaves the set of solvable inputs unchanged. -/
theorem solv_eq_of_all (st : s ≤ t)
    (keep : ∀ k, k ≤ s → ∀ x a, law k x a → law' k x a)
    (all : ∀ x, x ∈ solv law s) : solv law s = solv law' t :=
  Set.Subset.antisymm (solv_subset st keep) (fun x _ => all x)

/-- Theorem 21.32. Equality of the solvable sets is exactly what is
needed to retain all answers, including previous failures. -/
theorem preserve_iff (st : s ≤ t)
    (keep : ∀ k, k ≤ s → ∀ x a, law k x a → law' k x a) :
    (∀ x z, valid law s x z → valid law' t x z) ↔ solv law s = solv law' t := by
  constructor
  · intro h
    refine Set.Subset.antisymm (solv_subset st keep) ?_
    intro x hx
    by_contra he
    exact valid_none.mp (h x none (valid_none.mpr he)) hx
  · intro he x z hz
    cases z with
    | none =>
      rw [valid_none, he] at hz
      exact valid_none.mpr hz
    | some r => exact preserve_repair st keep hz

end SHIGURE.Overwrite.Choice
