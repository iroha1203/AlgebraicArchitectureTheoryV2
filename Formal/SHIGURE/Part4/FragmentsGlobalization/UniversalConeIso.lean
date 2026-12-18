import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTwoTerms
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeSquare
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFreeIso

/-! # The cone description of the entire cotangent complex -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic KaehlerDifferential
open scoped TensorProduct

/-- Identify the free presentation complex with the cone by the fixed bases. -/
def coneIso : K A ≅ SingleCone.cone absoluteMap := by
  refine TwoTerms.iso (X := K A) (Y := SingleCone.cone absoluteMap)
    (relationsIso A ≪≫ sourceIso ≪≫ SingleCone.minusOne absoluteMap)
    (changesIso A ≪≫ targetIso ≪≫ SingleCone.zero absoluteMap)
    (K_zero A) (SingleCone.outside absoluteMap) ?_
  simp only [Iso.trans_hom,Category.assoc,SingleCone.square,K_d,Iso.inv_hom_id_assoc]
  rw [← Category.assoc sourceIso.hom,form_square,Category.assoc]

/-- The actual cone on the map of absolute differentials represents the
relative complex without truncating it. -/
def derivedCone [HasDerivedCategory.{w} (ModuleCat.{0} A)] :
    DerivedCategory.Q.obj (Cotangent.cochain (CommAlgCat.of S A)) ≅
      DerivedCategory.Q.obj (SingleCone.cone absoluteMap) :=
  freeIso ≪≫ DerivedCategory.Q.mapIso coneIso

end SHIGURE.Universal
