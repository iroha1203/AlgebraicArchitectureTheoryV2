import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinHorizontal
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinExact

/-! # Exact augmented rows on the variables of relative forms (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open CategoryTheory AlgebraicTopology PolynomialResolution
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- At every vertical degree, every linear combination of labels over B
lifts to the corresponding combination in horizontal degree zero. -/
theorem row_surjective (j : ℕ) : Function.Surjective (push A (labelAug f j 0)) :=
  push_aug_surjective A _ (horizontalRetraction f j) 0

/-- Exactness at the first free module on the variables of relative forms. -/
theorem row_exact_zero (j : ℕ) :
    Function.Exact (boundary A (labelFace f j) 0) (push A (labelAug f j 0)) :=
  exact_vertex A _ (horizontalRetraction f j)

/-- Each positive cycle is a boundary in the actual horizontal row for
every vertical degree. -/
theorem row_exact_succ (j n : ℕ) :
    Function.Exact (boundary A (labelFace f j) (n+1)) (boundary A (labelFace f j) n) :=
  exact_positive A _ (horizontalRetraction f j) n (boundary_sq f j n)

end SHIGURE.Transitivity.Prism
