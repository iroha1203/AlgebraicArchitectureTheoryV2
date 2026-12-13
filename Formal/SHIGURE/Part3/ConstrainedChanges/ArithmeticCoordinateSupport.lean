import Mathlib.Algebra.MvPolynomial.Variables

/-! # Retained coordinates of polynomial Law coefficients -/

universe u

namespace SHIGURE.ConstrainedChanges.DiagramLaws

open MvPolynomial

/-- Support lemma for context restriction in Theorem 8.6. Once the vertex Law
calculation shows that a coefficient depends only on the retained coordinates,
projection onto them gives the variable inclusion needed for `extraSupport`. -/
theorem vars_subset_of_endomorphism_congr {k σ : Type u} [CommRing k]
    (kept : Set σ) (p : MvPolynomial σ k)
    (h : ∀ f g : MvPolynomial σ k →ₐ[k] MvPolynomial σ k,
      (∀ i ∈ kept, f (X i) = g (X i)) → f p = g p) :
    (↑p.vars : Set σ) ⊆ kept := by
  classical
  let project : MvPolynomial σ k →ₐ[k] MvPolynomial kept k :=
    aeval (fun i : σ => if hi : i ∈ kept then (X (⟨i, hi⟩ : kept) : MvPolynomial kept k) else 0)
  have hp : p = rename (Subtype.val : kept → σ) (project p) := by
    refine h (AlgHom.id k _) ((rename (Subtype.val : kept → σ)).comp project) ?_
    intro i hi
    simp [project, hi]
  rw [hp]
  intro j hj
  obtain ⟨i, _, rfl⟩ := mem_vars_rename (Subtype.val : kept → σ) (project p) hj
  exact i.property

end SHIGURE.ConstrainedChanges.DiagramLaws
