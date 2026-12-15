import Formal.SHIGURE.Part4.HomologicalFoundations.FittingComparison
import Formal.SHIGURE.Part4.HomologicalFoundations.MinorTensor

/-!
# Fitting ideals and arbitrary base change (Appendix C.9, Lemma C.11)

Implementation notes. Use finite presentation in the sense of mathlib.
The chosen finite generator lists only establish existence of the ideal.
The computation rule works with arbitrary finite index types. Scalar
extension puts the scalar algebra on the left as in LinearMap.baseChange.
-/

noncomputable section
namespace SHIGURE.Fitting

open Matrix TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  [Module.FinitePresentation R M]

/-- C.11, realize finite presentation by an actual finite matrix over R. -/
theorem exists_presentation :
    ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) R) (p : (Fin m → R) →ₗ[R] M),
      Function.Surjective p ∧ Function.Exact D.mulVecLin p := by
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R M
  letI := Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker p hp)
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R (LinearMap.ker p)
  let g := (LinearMap.ker p).subtype.comp f
  refine ⟨m, n, LinearMap.toMatrix' g, p, hp, ?_⟩
  have he : (LinearMap.toMatrix' g).mulVecLin = g :=
    LinearMap.ext (LinearMap.toMatrix'_mulVec g)
  rw [he, LinearMap.exact_iff]
  exact ((LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hf)).trans
    (Submodule.range_subtype _)).symm

/-- A value realized by a finite presentation, before removing the choice. -/
theorem exists_value (i : ℕ) :
    ∃ I : Ideal R, ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) R) (p : (Fin m → R) →ₗ[R] M),
      Function.Surjective p ∧ Function.Exact D.mulVecLin p ∧ I = ofMatrix D i := by
  obtain ⟨m, n, D, p, hp, he⟩ := exists_presentation R M
  exact ⟨_, m, n, D, p, hp, he, rfl⟩

/-- The i-th Fitting ideal of the finitely presented module M, Appendix C.9. -/
def fittingIdeal (i : ℕ) : Ideal R :=
  (exists_value R M i).choose

variable {R M}

/-- C.11, compute the intrinsic ideal from any finite presentation. -/
theorem fittingIdeal_eq {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n R) (p : (m → R) →ₗ[R] M) (hp : Function.Surjective p)
    (hd : Function.Exact D.mulVecLin p) (i : ℕ) :
    fittingIdeal R M i = ofMatrix D i := by
  obtain ⟨_, _, E, q, hq, he, hi⟩ := (exists_value R M i).choose_spec
  exact hi.trans (presentation_independent hq he hp hd i)

/-- C.11, Fitting ideals commute with base change along any commutative
algebra map, without a flatness assumption. -/
theorem fittingIdeal_baseChange (R : Type u) [CommRing R] (S : Type w) [CommRing S]
    [Algebra R S] (M : Type v) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    (i : ℕ) :
    fittingIdeal S (S ⊗[R] M) i = Ideal.map (algebraMap R S) (fittingIdeal R M i) := by
  obtain ⟨_, _, D, p, hp, hd⟩ := exists_presentation R M
  obtain ⟨q, hq, he⟩ := presentation_baseChange S D p hp hd
  rw [fittingIdeal_eq _ q hq he, fittingIdeal_eq D p hp hd, ofMatrix_eq_minors, ofMatrix_eq_minors, minors_map]

end SHIGURE.Fitting
