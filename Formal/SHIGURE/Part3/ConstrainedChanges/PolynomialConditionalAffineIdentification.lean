import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartChanges

/-! # A rectangular matrix square in actual geometric frames -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory RealizationFamilies SchemeDescent

section FramedMatrices

variable {X : Scheme.{u}} {E F G : X.Modules} {l m n : ℕ}

/-- In the prescribed frames, the matrix of a composite is the product in composition order. -/
private theorem framed_matrix_comp (source : Marked.freeModuleSheaf X l ≅ E)
    (middle : Marked.freeModuleSheaf X m ≅ F) (target : Marked.freeModuleSheaf X n ≅ G)
    (f : E ⟶ F) (g : F ⟶ G) :
    freeChartLinearMapMatrixEquiv source target (f ≫ g) =
      freeChartLinearMapMatrixEquiv middle target g * freeChartLinearMapMatrixEquiv source middle f := by
  simp only [freeChartLinearMapMatrixEquiv_apply, ← freeSheafLinearMapMatrix_comp]
  congr 1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The two products in a rectangular matrix comparison are exactly
the square of the four independently framed sheaf maps. -/
theorem framed_matrix_square_iff {E₀ E₁ F₀ F₁ : X.Modules} {m₀ m₁ n₀ n₁ : ℕ}
    (s₀ : Marked.freeModuleSheaf X m₀ ≅ E₀) (s₁ : Marked.freeModuleSheaf X m₁ ≅ E₁)
    (t₀ : Marked.freeModuleSheaf X n₀ ≅ F₀) (t₁ : Marked.freeModuleSheaf X n₁ ≅ F₁)
    (a₀ : E₀ ⟶ F₀) (a₁ : E₁ ⟶ F₁) (p : E₀ ⟶ E₁) (q : F₀ ⟶ F₁) :
    (freeChartLinearMapMatrixEquiv t₀ t₁ q * freeChartLinearMapMatrixEquiv s₀ t₀ a₀ =
      freeChartLinearMapMatrixEquiv s₁ t₁ a₁ * freeChartLinearMapMatrixEquiv s₀ s₁ p) ↔
      a₀ ≫ q = p ≫ a₁ := by
  rw [← framed_matrix_comp, ← framed_matrix_comp]
  exact (freeChartLinearMapMatrixEquiv s₀ t₁).injective.eq_iff

end FramedMatrices

end SHIGURE.PolynomialRealizations
