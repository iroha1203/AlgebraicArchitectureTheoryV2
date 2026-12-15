import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraForms
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraZero
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentKProjective
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Polynomial algebras have cotangent complex in degree zero (C.1)

Use the augmentation to differentials, which works in degree zero without
any freeness hypothesis. A choice of variables supplies a section proving
positive exactness. It has no effect on the comparison map.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory PolynomialResolution
universe u w
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The canonical comparison is a quasi-isomorphism when evaluation splits. -/
theorem quasiIso_of_section (s : A →ₐ[k] stage A 1)
    (hs : (evaluate A 0).comp s = AlgHom.id k A) :
    QuasiIso (toDifferentials A) := by
  constructor
  intro i
  cases i with
  | zero => exact toDifferentials_at_zero A
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact full_exact_of_section A s hs n
    · apply ChainComplex.exactAt_succ_single_obj

/-- A polynomial coordinate system gives the section without any bound
on the cardinality of its indexing type. -/
theorem quasiIso_of_coordinates {ι : Type u} (e : MvPolynomial ι k ≃ₐ[k] A) :
    QuasiIso (toDifferentials A) := by
  let f : MvPolynomial ι k →ₐ[k] stage A 1 :=
    MvPolynomial.aeval fun i => name A 0 (e (MvPolynomial.X i))
  have hf : (evaluate A 0).comp f = e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    simp only [f, MvPolynomial.aeval_X, evaluate_name]
    rfl
  apply quasiIso_of_section A (f.comp e.symm.toAlgHom)
  ext x
  exact (DFunLike.congr_fun hf (e.symm x)).trans (e.apply_symm_apply x)

/-- Integer-graded comparison with the Kähler module in degree zero. -/
def differentialsIso [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (h : QuasiIso (toDifferentials A)) :
    DerivedCategory.Q.obj (cochain A) ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of A Ω[A⁄k])) :=
  asIso (DerivedCategory.Q.map
    (HomologicalComplex.extendMap (toDifferentials A) ComplexShape.embeddingDownNat)) ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso
      ComplexShape.embeddingDownNat (ModuleCat.of A Ω[A⁄k]) 0 0 rfl)

/-- Second comparison of C.1 for any polynomial algebra over k. -/
def polynomialIso [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    {ι : Type u} (e : MvPolynomial ι k ≃ₐ[k] A) :
    DerivedCategory.Q.obj (cochain A) ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of A Ω[A⁄k])) :=
  differentialsIso A (quasiIso_of_coordinates A e)

end SHIGURE.Cotangent

namespace SHIGURE.Cotangent
open CategoryTheory PolynomialResolution

/-- Countably many variables over the integers. The algebra section gives
the quasi-isomorphism, whereas the set section fails even at zero. -/
theorem countable_comparison :
    let A := CommAlgCat.of ℤ (MvPolynomial ℕ ℤ)
    QuasiIso (toDifferentials A) ∧
      freeSection ℤ ℕ 0 ≠ name A 0 0 :=
  ⟨quasiIso_of_section (CommAlgCat.of ℤ (MvPolynomial ℕ ℤ)) (freeSection ℤ ℕ) (freeSection_spec ℤ ℕ), freeSection_ne ℤ ℕ⟩

end SHIGURE.Cotangent
