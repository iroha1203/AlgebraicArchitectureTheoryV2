import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Pointwise coordinates for the direct sum of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Split
open CategoryTheory CategoryTheory.Limits
universe a

variable {X Y Z : CochainComplex Ab.{a} ℕ}

/-- The additive coordinate changes in each degree of the new complex,
with the actual differential in each of the two factors. -/
structure Coordinates (Z X Y : CochainComplex Ab.{a} ℕ) where
  /-- Coordinates on terms, including trivial terms in the tail. -/
  read : ∀ i, Z.X i ≃+ X.X i × Y.X i
  /-- Comparison of the differentials in successive degrees. -/
  step : ∀ i (z : Z.X i), read (i + 1) (Z.d i (i + 1) z) =
    (X.d i (i + 1) (read i z).1, Y.d i (i + 1) (read i z).2)

/-- Assemble additive maps into a cochain map using the successor test. -/
def assemble (f : ∀ i, Z.X i →+ X.X i)
    (hf : ∀ i (z : Z.X i), f (i+1) (Z.d i (i+1) z) = X.d i (i+1) (f i z)) :
    Z ⟶ X where
  f i := AddCommGrpCat.ofHom (f i)
  comm' i j h := by
    change i + 1 = j at h
    subst j
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => (hf i z).symm)

end SHIGURE.Ariadne.Subdivision.Split
