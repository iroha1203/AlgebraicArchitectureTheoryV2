import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPullIso
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFreeIso
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalOrigin

/-! # Derived tensor at the prescribed zero point

Proposition 13.7(4). The point is the origin of the parameter family. K-projectivity
from Appendix C.1 and the free model justifies extending the
comparison even along this particular coefficient map.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory Dyadic
namespace Pull

/-- Use the coefficient extension functor along the actual zero point. -/
abbrev extend := ModuleCat.extendScalars.{0,0,0} origin.toRingHom

/-- Compute derived scalar extension on the full K-projective standard complex. -/
abbrev derived : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  letI := additive origin.toRingHom
  (extend.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (Cotangent.cochain (CommAlgCat.of S A))

/-- The relative comparison is a homotopy equivalence of projective models. -/
def representatives :
    HomotopyEquiv (Cotangent.cochain (CommAlgCat.of S A)) (K A) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} A)
  haveI := Cotangent.cochain_isKProjective (CommAlgCat.of S A)
  haveI := K_model A
  exact HomotopyCategory.homotopyEquivOfIso (projectiveIso freeIso)

/-- The extension of the original standard complex is homotopy equivalent
to the signed free complex K over the integers. -/
def pullback : HomotopyEquiv derived (K ℤ) := by
  letI := additive origin.toRingHom
  exact (extend.mapHomotopyEquiv representatives).trans
    (HomotopyEquiv.ofIso (iso origin.toRingHom))

/-- The resulting derived isomorphism at the chosen origin. -/
def pullbackIso [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    DerivedCategory.Q.obj derived ≅ DerivedCategory.Q.obj (K ℤ) := by
  haveI := pullback.quasiIso_hom
  exact asIso (DerivedCategory.Q.map pullback.hom)

end Pull

end SHIGURE.Universal
