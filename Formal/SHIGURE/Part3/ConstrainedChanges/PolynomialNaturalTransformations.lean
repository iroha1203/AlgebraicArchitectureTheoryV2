import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalMaps
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# The generic-input correspondence as mathlib natural transformations

Lemma 8.4's natural maps are the natural transformations between coordinate
functors on the category of commutative coefficient algebras.

## Implementation notes

The unbundled `NaturalMap` API lets the algebra and its instances remain
explicit in evaluation formulas. This file identifies that API with the
standard bundled natural-transformation type, preserving every component.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialNaturalMaps

open CategoryTheory

variable (R : Type u) [CommRing R] (ι κ : Type u)

/-- The usual coordinate-space functor on commutative `R`-algebras. -/
def coordinateFunctor : CommAlgCat.{u} R ⥤ Type u where
  obj S := ι → S
  map f x := f.hom ∘ x

variable {R ι κ}

/-- An unbundled semantic family gives an actual mathlib natural transformation. -/
def toNatTrans (F : NaturalMap R ι κ) : coordinateFunctor R ι ⟶ coordinateFunctor R κ where
  app S := F.app S
  naturality S T f := by
    funext x i
    exact (F.naturality f.hom x i).symm

/-- Read the unbundled semantic family from an actual natural transformation. -/
def ofNatTrans (η : coordinateFunctor R ι ⟶ coordinateFunctor R κ) : NaturalMap R ι κ where
  app S _ _ := η.app (CommAlgCat.of R S)
  naturality f x i := by
    exact (congrFun (congrFun (η.naturality (CommAlgCat.ofHom f)) x) i).symm

/-- The unbundled and bundled natural-map APIs have the same components. -/
def naturalTransformationEquiv :
    NaturalMap R ι κ ≃ (coordinateFunctor R ι ⟶ coordinateFunctor R κ) where
  toFun := toNatTrans
  invFun := ofNatTrans
  left_inv F := by
    apply NaturalMap.ext
    intro S inst alg
    rfl
  right_inv η := by
    ext S x
    rfl

/-- Lemma 8.4 directly in mathlib's category of commutative algebras. -/
def polynomialNaturalTransformationEquiv :
    (κ → MvPolynomial ι R) ≃ (coordinateFunctor R ι ⟶ coordinateFunctor R κ) :=
  polynomialEquiv.trans naturalTransformationEquiv

end SHIGURE.ConstrainedChanges.PolynomialNaturalMaps
