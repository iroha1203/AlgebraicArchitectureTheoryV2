import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedAlgebra
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedMap
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedProjective

/-!
# Comparison with Tor for the simplicial algebra model (C.3)

Use the normalized resolution before tensoring for the projective model.
The additive comparison transports it to the normalization after tensoring,
without a flatness hypothesis on either algebra.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory AlgebraicTopology DerivedTensor
universe u
variable {k : Type u} [CommRing k] (A B : CommAlgCat.{u} k)

/-- The underlying normalized intersection is the tensor complex on the
projective resolution supplied by the original simplicial algebra. -/
def intersectionIso :
    intersectionComplex A B ≅ model (moduleResolution A) (ModuleCat.of k B) := by
  unfold intersectionComplex
  rw [intersection_underlying]
  exact (normalizedMapIso (tensor (ModuleCat.of k B)) (modules A).left).symm

/-- Appendix C.3 in every degree, with no quotient or flatness restriction. -/
def intersectionTor (n : ℕ) :
    (intersectionComplex A B).homology n ≅ tor (ModuleCat.of k A) (ModuleCat.of k B) n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (intersectionIso A B) ≪≫
    (torIso (moduleResolution A) (ModuleCat.of k B) n).symm

/-- Direct comparison with the explicit free resolution by generators
indexed by elements, including degree zero. -/
def intersectionFree (n : ℕ) :
    (intersectionComplex A B).homology n ≅
      (model (resolution (ModuleCat.of k A)) (ModuleCat.of k B)).homology n :=
  intersectionTor A B n ≪≫ torIso _ _ _

end SHIGURE.PolynomialResolution
