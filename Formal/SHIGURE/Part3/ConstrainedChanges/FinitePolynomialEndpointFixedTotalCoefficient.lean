import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointTheoryCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineEndpointCoefficient

/-! # The fixed whole realization uses the same normalized coefficient comparison -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory Opposite PolynomialRealizations SemanticChanges
  PolynomialTotalTerminals PolynomialIndexedCoefficients
  Pseudofunctor.CoGrothendieck FinitePolynomialConditionalAffine
open scoped CategoryTheory.Pseudofunctor.StrongTrans



variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U] [Algebra R S] [Algebra R U]

private abbrev poly := polynomialCoefficientFamily

private abbrev fixedFromMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)

private abbrev fixedTestMap (b : S →ₐ[R] U) : CommRingCat.of S ⟶ CommRingCat.of U :=
  CommRingCat.ofHom b.toRingHom

private theorem fixedCoeffMaps (b : S →ₐ[R] U) :
    fixedFromMap R S ≫ fixedTestMap b = fixedFromMap R U :=
  CommRingCat.hom_ext (RingHom.ext fun r => b.commutes r)

/-- Read the forward arrow of the same comparison in the original theory fiber. -/
private theorem fixedTheoryCoefficientIso_hom_formula
    (a : TotalCategory (polynomialTotalSemantics R)) (b : S →ₐ[R] U) :
    (fixedTheoryCoefficientIso a.fiber b).hom =
      (poly.coefficientComposition (fixedFromMap R S) (fixedTestMap b) a.base).hom.app a.fiber ≫
      eqToHom (congrArg (fun j => (poly.coefficientChange j a.base).obj a.fiber)
        (fixedCoeffMaps b)) := rfl

/-- The actual normalized fixed endpoint transport in the core is the
inclusion of the same normalized comparison in its original theory fiber. -/
theorem fixedAtTestCoefficientIso_hom_inclusion
    (a : TotalCategory (polynomialTotalSemantics R)) (b : S →ₐ[R] U) :
    ((fixedAtTestCoefficientIso ⟨a⟩ b).hom).iso.hom =
      (ι (polynomialTotalSemantics U) a.base).map (fixedTheoryCoefficientIso a.fiber b).hom := by
  rw [fixedAtTestCoefficientIso_hom, fixedTheoryCoefficientIso_hom_formula]
  exact normalizedTotalCoefficientIso_hom_inclusion poly
    (fixedFromMap R S) (fixedTestMap b) (fixedFromMap R U) (fixedCoeffMaps b) a

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
