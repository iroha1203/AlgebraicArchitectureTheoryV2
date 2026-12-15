import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialExtra
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialExact
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The augmented polynomial resolution (C.1 and C.3)

Implementation notes. Take the normalized complex of the underlying modules
of the simplicial algebra. Its augmentation to A in degree zero is a
quasi-isomorphism. Projectivity of normalized terms is a separate question.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory AlgebraicTopology Simplicial Opposite
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The normalized complex of the actual polynomial stages. -/
abbrev complex := normalized (modules A)

/-- The unnormalized terms are free k-modules with monomial bases. -/
theorem stage_free (n : ℕ) : Module.Free k ((modules A).left _⦋n⦌) :=
  inferInstanceAs (Module.Free k (MvPolynomial (stage A n) k))

/-- The normalized augmentation of the free simplicial algebra. -/
def augmentation : complex A ⟶ (ChainComplex.single₀ _).obj (ModuleCat.of k A) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨projection (modules A),
    ModuleCat.hom_ext (projection_exact _ (extra A)).linearMap_comp_eq_zero⟩

/-- In degree zero, include in the polynomial algebra and evaluate each name. -/
theorem augmentation_zero : (augmentation A).f 0 = projection (modules A) := by
  simp only [augmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

/-- The concrete positive-degree exactness of the polynomial resolution. -/
theorem exactAt_succ (n : ℕ) : (complex A).ExactAt (n+1) :=
  normalized_exactAt _ (extra A) n

/-- Normalization resolves the underlying module of the original algebra. -/
theorem augmentation_quasiIso : QuasiIso (augmentation A) :=
  ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
          ModuleCat.epi_iff_surjective]
        dsimp only [HomologicalComplex.shortComplexFunctor']
        rw [augmentation_zero]
        exact ⟨projection_exact _ (extra A), projection_surjective _ (extra A)⟩
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply exactAt_succ
      · apply ChainComplex.exactAt_succ_single_obj⟩

end SHIGURE.PolynomialResolution
