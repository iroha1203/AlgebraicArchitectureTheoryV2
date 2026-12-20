import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Hits

/-! # Additional observations preserve sufficiency

Theorems 20.22 and 20.25, monotonicity used in Proposition 20.26.

## Implementation notes

The inclusion for public matching sets points in the opposite direction
to the inclusion of selected indices. The actual matching set is fixed,
so excluding false matches never removes a genuinely compatible tuple.
These properties do not use an enumeration of candidates.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

universe i d x w j z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} (M : Menu S J) {Z : I → Type z}
variable (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))
variable {s t : Finset J}

/-- A selected local distinction persists after adding more readings. -/
theorem local_refine (h : s ⊆ t) (i : I) {x y : X i} (he : M.r t i x = M.r t i y) :
    M.r s i x = M.r s i y := by
  obtain ⟨h₀, h₁⟩ := (M.r_eq_iff t i x y).mp he
  exact (M.r_eq_iff s i x y).mpr ⟨h₀, fun j hj => h₁ j (h hj)⟩

/-- Checking more shared coordinates shrinks the set of public matches. -/
theorem published_antitone (h : s ⊆ t) :
    S.published (lawful e ok) (M.u t) ⊆ S.published (lawful e ok) (M.u s) := by
  intro x hx d
  obtain ⟨h₀, h₁⟩ := (M.u_eq_iff t d _ _).mp (hx d)
  exact (M.u_eq_iff s d _ _).mpr ⟨h₀, fun j hj => h₁ j (h hj)⟩

/-- For all choices, actual matches are retained. -/
theorem actual_persists (s : Finset J) :
    S.actual (lawful e ok) ⊆ S.published (lawful e ok) (M.u s) :=
  S.actual_subset_published _ _

/-- Theorem 20.25 and Proposition 20.26. Supersets of sufficient choices
are sufficient on exactly the same candidate and Law data. -/
theorem sufficient_mono : Monotone (M.Sufficient e ok) := by
  rintro s t h ⟨hv, hf⟩
  exact ⟨fun i => (hv i).refine fun _ _ => M.local_refine h i,
    (S.faithful_iff _ _).mpr fun x hx =>
      (S.faithful_iff _ _).mp hf x (M.published_antitone e ok h hx)⟩

/-- Testing all candidates detects existence of any successful selection. -/
theorem exists_iff_all [Fintype J] :
    (∃ s, M.Sufficient e ok s) ↔ M.Sufficient e ok Finset.univ :=
  ⟨fun ⟨s, h⟩ => M.sufficient_mono e ok (Finset.subset_univ s) h, fun h => ⟨_, h⟩⟩

end SHIGURE.LocalVisibility.Supplement.Menu
