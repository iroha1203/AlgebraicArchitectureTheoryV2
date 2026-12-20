import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Separators

/-! # Hitting precisely the failure sets

Theorem 20.25 and equation (20.9).

## Implementation notes

The proof first treats arbitrary candidate spaces, to allow the same
criterion on the infinite affine images of Proposition 20.26. Equality
of the selected local values uses the evaluated pair itself. A matched
tuple is checked on all its actual shared coordinates. No local or
global solution is assumed to exist.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

universe i d x w j z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} (M : Menu S J) {Z : I → Type z}
variable (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))

/-- The logical form of (20.9) before constructing the finite separation sets. -/
theorem sufficient_iff_separates (s : Finset J) :
    M.Sufficient e ok s ↔ ∀ b : M.Failure e ok, ∃ j ∈ s, M.Separates b j := by
  constructor
  · rintro ⟨hv, hf⟩ (p | x)
    · by_contra h
      have he := (M.pair_remains_iff (ok := ok) s p).mpr h
      exact p.2.property.2 ((visible_iff _ _).mp (hv p.1) he)
    · by_contra h
      have he := (M.family_remains_iff s x).mpr h
      exact x.property.2 ((S.faithful_iff _ _).mp hf x.val he)
  · intro h
    constructor
    · intro i
      apply (visible_iff _ _).mpr
      intro x y hr
      by_contra hn
      let p : M.BadPair e := ⟨i, ⟨(x, y), ((M.r_eq_iff s i x y).mp hr).1, hn⟩⟩
      exact (M.pair_remains_iff (ok := ok) s p).mp hr (h (.inl p))
    · apply (S.faithful_iff _ _).mpr
      intro x hx
      by_contra hn
      let y : M.BadFamily e ok := ⟨x, fun d => ((M.u_eq_iff s d _ _).mp (hx d)).1, hn⟩
      exact (M.family_remains_iff s y).mp hx (h (.inr y))

/-- No additions are needed exactly when neither initial failure exists. -/
theorem empty_iff_no_failure :
    M.Sufficient e ok ∅ ↔ IsEmpty (M.Failure e ok) := by
  rw [sufficient_iff_separates]
  exact ⟨fun h => ⟨fun b => by obtain ⟨j, hj, _⟩ := h b; exact Finset.notMem_empty j hj⟩,
    fun h b => (h.false b).elim⟩

/-- A false match or local pair with no separator rules out every choice. -/
theorem no_completion (b : M.Failure e ok) (h : ∀ j, ¬ M.Separates b j) :
    ¬ ∃ s, M.Sufficient e ok s := by
  rintro ⟨s, hs⟩
  obtain ⟨j, _, hj⟩ := (M.sufficient_iff_separates e ok s).mp hs b
  exact h j hj

variable [Fintype J]

/-- Choosing all candidates suffices exactly when each failure can be separated. -/
theorem all_iff_separable :
    M.Sufficient e ok Finset.univ ↔ ∀ b : M.Failure e ok, ∃ j, M.Separates b j := by
  simp only [sufficient_iff_separates, Finset.mem_univ, true_and]

variable [Fintype E] [∀ j i, DecidableEq ((M.extra j).localValue i)]
variable [∀ j d, DecidableEq ((M.extra j).sharedValue d)]

/-- Theorem 20.25, equation (20.9) for the computed separation sets. -/
theorem sufficient_iff_hits [DecidableEq J] (s : Finset J) :
    M.Sufficient e ok s ↔ ∀ b : M.Failure e ok, (s ∩ M.separators b).Nonempty := by
  simp only [sufficient_iff_separates, hit_iff]

/-- Theorem 20.25. There exists a sufficient completion exactly when
every separation set is nonempty. -/
theorem exists_iff_nonempty :
    (∃ s, M.Sufficient e ok s) ↔ ∀ b : M.Failure e ok, (M.separators b).Nonempty := by
  constructor
  · rintro ⟨s, hs⟩ b
    obtain ⟨j, _, hj⟩ := (M.sufficient_iff_separates e ok s).mp hs b
    exact ⟨j, (M.mem_separators b j).mpr hj⟩
  · intro h
    refine ⟨Finset.univ, (M.all_iff_separable e ok).mpr ?_⟩
    intro b
    obtain ⟨j, hj⟩ := h b
    exact ⟨j, (M.mem_separators b j).mp hj⟩

end SHIGURE.LocalVisibility.Supplement.Menu
