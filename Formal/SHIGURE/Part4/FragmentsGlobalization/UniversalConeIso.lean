import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTwoTerms
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeSquare
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFreeIso

/-! # The cone description of the entire cotangent complex

Main comparison for Proposition 13.7(4). The polynomial case of
Appendix C.1 and the chosen sign of the relations supply the free
model and the precise component maps used below.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic KaehlerDifferential
open scoped TensorProduct

/-- Chain comparison for Proposition 13.7(4). The two vanishing results
reduce compatibility to the square for the specified structural map. -/
def coneIso : K A ≅ SingleCone.cone absoluteMap := by
  refine TwoTerms.iso (X := K A) (Y := SingleCone.cone absoluteMap)
    (relationsIso A ≪≫ sourceIso ≪≫ SingleCone.minusOne absoluteMap)
    (changesIso A ≪≫ targetIso ≪≫ SingleCone.zero absoluteMap)
    (K_zero A) (SingleCone.outside absoluteMap) ?_
  simp only [Iso.trans_hom,Category.assoc,SingleCone.square,K_d,Iso.inv_hom_id_assoc]
  rw [← Category.assoc sourceIso.hom,form_square,Category.assoc]

/-- Component API for Proposition 13.7(4). The relation generators use
the positive parameter basis, fixing the sign of the residual. -/
theorem coneIso_hom_f_minus_one :
    coneIso.hom.f (-1) =
      (relationsIso A ≪≫ sourceIso ≪≫ SingleCone.minusOne absoluteMap).hom := rfl

/-- Component API for Proposition 13.7(4). The negative change basis
compensates for the sign of the relative differential. -/
theorem coneIso_hom_f_zero :
    coneIso.hom.f 0 =
      (changesIso A ≪≫ targetIso ≪≫ SingleCone.zero absoluteMap).hom := rfl

/-- Main cone description of Proposition 13.7(4). The full comparison
from Appendix C.1 applies by the polynomial vanishing proved for this
family. The derived category is the standard one for modules over A. -/
def derivedCone [HasDerivedCategory.{w} (ModuleCat.{0} A)] :
    DerivedCategory.Q.obj (Cotangent.cochain (CommAlgCat.of S A)) ≅
      DerivedCategory.Q.obj (SingleCone.cone absoluteMap) :=
  freeIso ≪≫ DerivedCategory.Q.mapIso coneIso

end SHIGURE.Universal
