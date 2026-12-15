import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialMoore
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Normalizing a last-face lift (Appendix C.1)

The algebra section for a polynomial algebra supplies a lift with prescribed
last face. The Moore differential uses the first face. For a cycle `x`,
replacing the lift `y` by `σᵢ x - y` moves its prescribed face from `i+1`
to `i` while keeping every other face zero.
-/

namespace SHIGURE.Cotangent
open CategoryTheory AlgebraicTopology Simplicial PolynomialResolution
universe u
variable {R : Type u} [CommRing R] (X : SimplicialObject (ModuleCat.{u} R))

/-- In the C.1 normalization argument, a degeneracy of a cycle has zero
faces away from the two indices where the face cancels the degeneracy. -/
private theorem degenerate_cycle_face {n : ℕ} {x : X _⦋n+1⦌}
    (hx : ∀ i : Fin (n+2), (X.δ i).hom x = 0)
    (i : Fin (n+2)) (j : Fin (n+3)) (h₀ : j ≠ i.castSucc) (h₁ : j ≠ i.succ) :
    (X.δ j).hom ((X.σ i).hom x) = 0 := by
  obtain ⟨k, l, e⟩ : ∃ (k : Fin (n+2)) (l : Fin (n+1)),
      X.σ i ≫ X.δ j = X.δ k ≫ X.σ l := by
    rcases lt_or_gt_of_ne h₀ with h | h
    · cases i using Fin.cases with
      | zero => exact (Fin.not_lt_zero j h).elim
      | succ i =>
        cases j using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) h).elim
        | cast j =>
          have hj : j ≤ i.castSucc :=
            Fin.le_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp h)
          exact ⟨j, i, X.δ_comp_σ_of_le hj⟩
    · have hj : i.succ < j := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp h) h₁.symm
      exact ⟨_, _, X.δ_comp_σ_of_gt' hj⟩
  have he : (X.δ j).hom ((X.σ i).hom x) = (X.σ l).hom ((X.δ k).hom x) :=
    ConcreteCategory.congr_hom e x
  rw [he, hx, map_zero]

/-- A last-face lift of a cycle in C.1 gives a lift at any chosen face
by successive subtraction from degeneracies of the cycle. -/
private theorem lift_at_face {n : ℕ} {x : X _⦋n+1⦌}
    (hx : ∀ i : Fin (n+2), (X.δ i).hom x = 0) (y : X _⦋n+2⦌)
    (hy : ∀ i : Fin (n+2), X.δ i.castSucc y = 0) (he : X.δ (Fin.last (n+2)) y = x)
    (i : Fin (n+3)) : ∃ z : X _⦋n+2⦌, (X.δ i).hom z = x ∧
      ∀ j : Fin (n+3), j ≠ i → (X.δ j).hom z = 0 := by
  induction i using Fin.reverseInduction with
  | last =>
    refine ⟨y, he, ?_⟩
    intro j hj
    cases j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j => exact hy j
  | cast i ih =>
    obtain ⟨z, hz, hz'⟩ := ih
    refine ⟨(X.σ i).hom x - z, ?_, ?_⟩
    · rw [map_sub, hz' i.castSucc (ne_of_lt Fin.castSucc_lt_succ), sub_zero]
      exact ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := i)) x
    · intro j hj
      rw [map_sub]
      by_cases h : j = i.succ
      · subst j
        rw [hz, sub_eq_zero]
        exact ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := i)) x
      · rw [degenerate_cycle_face X hx i j hj h, hz' j h, sub_zero]

/-- Positive exactness criterion for the second comparison of C.1. The
section of polynomial evaluation provides the last-face lifts on forms. -/
theorem normalized_exact_of_last (n : ℕ)
    (h : ∀ x : X _⦋n+1⦌, (∀ i : Fin (n+2), X.δ i x = 0) →
      ∃ y : X _⦋n+2⦌, (∀ i : Fin (n+2), X.δ i.castSucc y = 0) ∧
        X.δ (Fin.last (n+2)) y = x) :
    ((normalizedMooreComplex _).obj X).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro x
  constructor
  · intro hx
    have hc : ∀ i : Fin (n+2), (X.δ i).hom (incl X (n+1) x) = 0 := by
      intro i
      cases i using Fin.cases with
      | zero =>
        exact (ConcreteCategory.congr_hom (incl_d X n) x).symm.trans
          ((congrArg (incl X n).hom hx).trans (map_zero _))
      | succ i => exact (incl_range X n _).mp ⟨x, rfl⟩ i
    obtain ⟨y, hy, he⟩ := h _ hc
    obtain ⟨z, hz, hz'⟩ := lift_at_face X hc y hy he 0
    obtain ⟨w, rfl⟩ := (incl_range X (n+1) z).mpr fun i => hz' i.succ (Fin.succ_ne_zero i)
    exact ⟨w, incl_injective X (n+1)
      ((ConcreteCategory.congr_hom (incl_d X (n+1)) w).trans hz)⟩
  · rintro ⟨w, rfl⟩
    exact ConcreteCategory.congr_hom
      (((normalizedMooreComplex _).obj X).d_comp_d (n+2) (n+1) n) w

end SHIGURE.Cotangent
