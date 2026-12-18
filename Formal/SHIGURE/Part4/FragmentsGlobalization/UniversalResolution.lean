import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDegrees
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTwoTerms
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicResolution

/-! # The signed chain isomorphism to the dyadic resolution

Proposition 13.7(4). The integral form of the comparison uses the exact sequence of
the dyadic localization and the basis of the pulled-back complex.

## Implementation notes

Place the first map of the actual short exact resolution in degrees
minus one and zero using the cone on single objects. The sign on the
change term keeps both the prescribed augmentation and the functional
on the relation term. Negating the relation term would change the latter.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory Dyadic
namespace Resolution

/-- Use the very same relation morphism as in the augmented resolution. -/
abbrev complex := SingleCone.cone resolution.f

/-- In degree minus one only the basis identification is needed. -/
def source : (K ℤ).X (-1) ≅ complex.X (-1) :=
  relationsIso ℤ ≪≫ SingleCone.minusOne resolution.f

/-- In degree zero the change generators acquire a minus sign. -/
def target : (K ℤ).X 0 ≅ complex.X 0 :=
  -(changesIso ℤ) ≪≫ SingleCone.zero resolution.f

/-- Both signs matter to the chain map condition. -/
theorem square : source.hom ≫ complex.d (-1) 0 =
    (K ℤ).d (-1) 0 ≫ target.hom := by
  change source.hom ≫ (SingleCone.cone resolution.f).d (-1) 0 = _
  change ((relationsIso ℤ).hom ≫ (SingleCone.minusOne resolution.f).hom) ≫ _ =
    _ ≫ (-((changesIso ℤ).hom ≫ (SingleCone.zero resolution.f).hom))
  rw [Category.assoc,SingleCone.square,K_d,
    show ModuleCat.ofHom (-b ℤ) = -resolution.f from rfl]
  simp only [Category.assoc,Preadditive.neg_comp,Preadditive.comp_neg,
    Iso.inv_hom_id_assoc,neg_neg]

/-- The requested isomorphism, in the grading of the derived pullback. -/
def iso : K ℤ ≅ complex :=
  TwoTerms.iso source target (K_zero ℤ) (SingleCone.outside resolution.f) square

/-- In the basis of the free relation term the degree minus one map is identity. -/
theorem relation_map (x : F ℤ) :
    (SingleCone.minusOne resolution.f).inv
      (iso.hom.f (-1) ((relationsIso ℤ).inv x)) = x := by
  change (SingleCone.minusOne resolution.f).inv (source.hom ((relationsIso ℤ).inv x)) = x
  simp [source]
  exact ConcreteCategory.congr_hom (SingleCone.minusOne resolution.f).hom_inv_id x

/-- On the other free term it is negation. -/
theorem change_map (x : F ℤ) :
    (SingleCone.zero resolution.f).inv
      (iso.hom.f 0 ((changesIso ℤ).inv x)) = -x := by
  change (SingleCone.zero resolution.f).inv (target.hom ((changesIso ℤ).inv x)) = -x
  simp [target]
  exact ConcreteCategory.congr_hom (SingleCone.zero resolution.f).hom_inv_id x

end Resolution

end SHIGURE.Universal
