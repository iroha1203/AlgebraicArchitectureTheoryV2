import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeRow

/-! # Transport of positive exactness to the relative term (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

open Grid
/-- Reading the horizontal chain isomorphism at one bidegree. -/
def relativeRepr (i j : ℕ) :
    (relativeGrid f).cell i j ≃ₗ[A] (Prism.labels f j i →₀ A) :=
  ((HomologicalComplex.eval _ _ i).mapIso (relativeChainIso f j)).toLinearEquiv

/-- The differential agrees with the boundary of the free module on the labels. -/
theorem relative_horizontal (i j : ℕ) :
    Prism.boundary A (Prism.labelFace f j) i ∘ₗ (relativeRepr f (i+1) j).toLinearMap =
      (relativeRepr f i j).toLinearMap ∘ₗ (relativeGrid f).h i j := by
  rw [Prism.boundary_eq]
  exact congrArg ModuleCat.Hom.hom ((relativeChainIso f j).hom.comm (i+1) i)

/-- All positive horizontal degrees of the relative term are exact. -/
theorem relative_positive (j i : ℕ) :
    Function.Exact ((relativeGrid f).h (i+1) j) ((relativeGrid f).h i j) :=
  (Function.Exact.iff_of_ladder_linearEquiv (relative_horizontal f (i+1) j)
    (relative_horizontal f i j)).mp (Prism.row_exact_succ f j i)

end SHIGURE.Transitivity
