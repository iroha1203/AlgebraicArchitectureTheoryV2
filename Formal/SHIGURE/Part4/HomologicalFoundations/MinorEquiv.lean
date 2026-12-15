import Formal.SHIGURE.Part4.HomologicalFoundations.MinorProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.FinitePresentation

/-!
# Changing the relation generators and coordinates (Appendix C.9, Lemma C.11)

Implementation notes. A comparison of the free covers takes relations into
relations. Lifting that map along the second relation matrix factors the
first matrix through the second after changing the generator coordinates.
-/

noncomputable section
namespace SHIGURE.Fitting

open Matrix
universe u v w x y z
variable {R : Type u} [CommRing R] {M : Type z} [AddCommGroup M] [Module R M]
  {m : Type v} {n : Type w} {a : Type x} {b : Type y}
  [Fintype m] [Fintype n] [Fintype a] [Fintype b]
  {D : Matrix m n R} {E : Matrix a b R}
  {p : (m → R) →ₗ[R] M} {q : (a → R) →ₗ[R] M}

omit [Fintype m] in
/-- C.11, a change of coordinates over M identifies the two minor ideals
in one direction, without assuming the relations are independent. -/
theorem minors_le_of_equiv (hd : Function.Exact D.mulVecLin p)
    (he : Function.Exact E.mulVecLin q) (e : (m → R) ≃ₗ[R] (a → R))
    (h : ∀ v, q (e v) = p v) (k : ℕ) : minors D k ≤ minors E k := by
  classical
  let f := E.mulVecLin.codRestrict (LinearMap.ker q) (fun x => (he _).mpr ⟨x, rfl⟩)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := (he y).mp y.property
    exact ⟨x, Subtype.ext hx⟩
  let g := (e.toLinearMap.comp D.mulVecLin).codRestrict (LinearMap.ker q)
    (fun x => (h _).trans ((hd _).mpr ⟨x, rfl⟩))
  obtain ⟨B, hB⟩ := Module.projective_lifting_property f g hf
  let A := LinearMap.toMatrix' e.symm.toLinearMap
  have eq : D = A * (E * LinearMap.toMatrix' B) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    have hx : E *ᵥ B x = e (D *ᵥ x) :=
      congrArg Subtype.val (DFunLike.congr_fun hB x)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, A,
      LinearMap.toMatrix'_mulVec, hx, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [eq]
  exact le_trans (minors_mul_le_right _ _ _) (minors_mul_le_left _ _ _)

/-- Invariance under changing the relations and identifying the free covers
of the same cardinality, as used in C.11. -/
theorem minors_of_equiv (hd : Function.Exact D.mulVecLin p)
    (he : Function.Exact E.mulVecLin q) (e : (m → R) ≃ₗ[R] (a → R))
    (h : ∀ v, q (e v) = p v) (k : ℕ) : minors D k = minors E k :=
  le_antisymm (minors_le_of_equiv hd he e h k) (minors_le_of_equiv he hd e.symm
    (fun v => by rw [← h, e.apply_symm_apply]) k)

end SHIGURE.Fitting
