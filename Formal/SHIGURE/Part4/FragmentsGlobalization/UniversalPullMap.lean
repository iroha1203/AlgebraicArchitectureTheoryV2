import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPullBasis

/-! # The two coordinates of the extended complex

Proposition 13.7(4). Identify the two extended terms over an arbitrary target ring.
The relation on the original free basis supplies the commuting square.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic
open scoped TensorProduct
namespace Pull
variable {R T : Type u} [CommRing R] [CommRing T] (g : R →+* T)

/-- The free bases intertwine the two signed maps. -/
theorem square :
    (ModuleCat.extendScalars g).map (ModuleCat.ofHom (-b R)) ≫ (identify g).hom =
      (identify g).hom ≫ ModuleCat.ofHom (-b T) := by
  apply ModuleCat.hom_ext
  apply (base g).ext
  intro n
  change (identify g).hom ((ModuleCat.extendScalars g).map (ModuleCat.ofHom (-b R))
    (base g n)) = -(b T ((identify g).hom (base g n)))
  rw [signed,map_neg,map_sub,map_add,identify_apply,identify_apply,relation,two_smul]

/-- Extension of scalars is additive without a flatness requirement. -/
theorem additive : (ModuleCat.extendScalars.{u,u,u} g).Additive where
  map_add := by
    intro X Y u v
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    simp [ModuleCat.ExtendScalars.map_tmul,TensorProduct.tmul_add]

attribute [local instance] additive

/-- Apply the actual functor to the projective representative. -/
abbrev model : CochainComplex (ModuleCat.{u} T) ℤ :=
  ((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K R)

/-- Both nontrivial terms are free after base change. -/
def source : (model g).X (-1) ≅ (K T).X (-1) :=
  (ModuleCat.extendScalars g).mapIso (relationsIso R) ≪≫ identify g ≪≫ (relationsIso T).symm

/-- Identify the changes using the very same basis. -/
def target : (model g).X 0 ≅ (K T).X 0 :=
  (ModuleCat.extendScalars g).mapIso (changesIso R) ≪≫ identify g ≪≫ (changesIso T).symm

/-- The identifying maps in both degrees form a commuting square. -/
theorem commutes :
    (source g).hom ≫ (K T).d (-1) 0 = (model g).d (-1) 0 ≫ (target g).hom := by
  change _ = (ModuleCat.extendScalars g).map ((K R).d (-1) 0) ≫ _
  rw [K_d,K_d]
  simp only [source,target,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,
    Category.assoc,Iso.inv_hom_id_assoc,Functor.map_comp]
  simp [← Category.assoc,square]

end Pull

end SHIGURE.Universal
