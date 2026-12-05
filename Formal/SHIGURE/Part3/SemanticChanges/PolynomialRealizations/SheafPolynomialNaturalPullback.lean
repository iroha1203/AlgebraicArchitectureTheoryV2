import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ModuleSheafNaturalMaps
import Formal.SHIGURE.Part2.Schemes.ModulePullbackConstraints

/-! # Pullback of independently specified polynomial natural operations

The operation on a test scheme is the original operation at the composite
test morphism. Only the native module pullback comparisons transport its
input and output. Coefficients are used later to prove the degree bound;
they are not part of the definition of semantic pullback.

Implementation notes: the point comparison below uses the existing module
pseudofunctor associativity theorem, with its actual equality transport.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

variable {X Y : Scheme.{u}}

/-- Combining the base pullback with a test pullback is natural in the actual test morphism. -/
theorem modulePointPullback_comp (f : Y ⟶ X) {T T' : Scheme.{u}}
    (g : T ⟶ Y) (h : T' ⟶ T) (E : X.Modules)
    (x : ModulePoint ((Scheme.Modules.pullback f).obj E) g) :
    modulePointPullbackOver
        (Over.homMk h (Category.assoc h g f).symm :
          Over.mk ((h ≫ g) ≫ f) ⟶ Over.mk (g ≫ f)) E
        (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) =
      modulePointPullback g h ((Scheme.Modules.pullback f).obj E) x ≫
        (Scheme.Modules.pullbackComp (h ≫ g) f).hom.app E := by
  change (RealizationFamilies.unitModulePullbackIso h).inv ≫
      (Scheme.Modules.pullback h).map (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) ≫
      (Scheme.Modules.pullbackComp h (g ≫ f)).hom.app E ≫
        (Scheme.Modules.pullbackCongr (Category.assoc h g f).symm).hom.app E =
    ((RealizationFamilies.unitModulePullbackIso h).inv ≫
      (Scheme.Modules.pullback h).map x ≫
        (Scheme.Modules.pullbackComp h g).hom.app ((Scheme.Modules.pullback f).obj E)) ≫
          (Scheme.Modules.pullbackComp (h ≫ g) f).hom.app E
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (modulePullback_assoc_hom h g f E)]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl,
    NatTrans.id_app, CategoryTheory.Category.comp_id]

namespace SheafNaturalMap

/-- Pull back the independent operation by evaluating it on each original composite test. -/
def pullback (f : Y ⟶ X) {E F : X.Modules} (η : SheafNaturalMap E F) :
    SheafNaturalMap ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F) where
  app T g x :=
    η.app T (g ≫ f) (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) ≫
      (Scheme.Modules.pullbackComp g f).inv.app F
  naturality g h x := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp (h ≫ g) f).hom.app F)).mp
    rw [← modulePointPullback_comp f g h F]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [η.naturality_over]
    rw [modulePointPullback_comp f g h E]

/-- The semantic pullback retains its independent value and both native composition comparisons. -/
@[simp] theorem pullback_app (f : Y ⟶ X) {E F : X.Modules}
    (η : SheafNaturalMap E F) (T : Scheme.{u}) (g : T ⟶ Y)
    (x : ModulePoint ((Scheme.Modules.pullback f).obj E) g) :
    (η.pullback f).app T g x =
      η.app T (g ≫ f) (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) ≫
        (Scheme.Modules.pullbackComp g f).inv.app F := rfl

/-- Pulling a native linear module map agrees with pulling its independent all-test operation. -/
theorem ofModuleHom_pullback (f : Y ⟶ X) {E F : X.Modules} (a : E ⟶ F) :
    (ofModuleHom a).pullback f = ofModuleHom ((Scheme.Modules.pullback f).map a) := by
  apply ext
  intro T g x
  dsimp only [pullback, ofModuleHom]
  have hn := (Scheme.Modules.pullbackComp g f).hom.naturality a
  change (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map a) ≫
      (Scheme.Modules.pullbackComp g f).hom.app F =
    (Scheme.Modules.pullbackComp g f).hom.app E ≫
      (Scheme.Modules.pullback (g ≫ f)).map a at hn
  apply (cancel_mono ((Scheme.Modules.pullbackComp g f).hom.app F)).mp
  simp only [Category.assoc, Iso.inv_hom_id_app, CategoryTheory.Category.comp_id]
  simpa only [Category.assoc] using (congrArg (fun k => x ≫ k) hn).symm

/-- Pullback preserves the original independent identity operation. -/
theorem identity_pullback (f : Y ⟶ X) (E : X.Modules) :
    (identity E).pullback f = identity ((Scheme.Modules.pullback f).obj E) := by
  apply ext
  intro T g x
  simp only [pullback_app, identity, Category.assoc, Iso.hom_inv_id_app]
  exact CategoryTheory.Category.comp_id x

/-- Pullback commutes with composition of the independently supplied operations. -/
theorem comp_pullback (f : Y ⟶ X) {E F G : X.Modules}
    (a : SheafNaturalMap E F) (b : SheafNaturalMap F G) :
    (a.comp b).pullback f = (a.pullback f).comp (b.pullback f) := by
  apply ext
  intro T g x
  simp only [pullback_app, comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Equal base morphisms transport an independent operation through the original pullback equality. -/
theorem congr_app {E F : X.Modules} (η : SheafNaturalMap E F)
    {T : Scheme.{u}} {g g' : T ⟶ X} (w : g = g') (x : ModulePoint E g) :
    η.app T g x ≫ (Scheme.Modules.pullbackCongr w).hom.app F =
      η.app T g' (x ≫ (Scheme.Modules.pullbackCongr w).hom.app E) := by
  subst g'
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl,
    NatTrans.id_app, CategoryTheory.Category.comp_id]

/-- Identity base change recovers every original value under the canonical module comparison. -/
theorem pullback_id_app {E F : X.Modules} (η : SheafNaturalMap E F)
    (T : Scheme.{u}) (g : T ⟶ X)
    (x : ModulePoint ((Scheme.Modules.pullback (𝟙 X)).obj E) g) :
    (η.pullback (𝟙 X)).app T g x ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId X).hom.app F) =
      η.app T g
        (x ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId X).hom.app E)) := by
  rw [modulePullback_mapId_hom g F, modulePullback_mapId_hom g E, pullback_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  exact η.congr_app (CategoryTheory.Category.comp_id g)
    (x ≫ (Scheme.Modules.pullbackComp g (𝟙 X)).hom.app E)

/-- Two base changes recover the composite operation under the native composition comparison. -/
theorem pullback_comp_app {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {E F : X.Modules} (η : SheafNaturalMap E F)
    (T : Scheme.{u}) (h : T ⟶ Z)
    (x : ModulePoint ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj E)) h) :
    ((η.pullback f).pullback g).app T h x ≫
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app F) =
      (η.pullback (g ≫ f)).app T h
        (x ≫ (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app E)) := by
  have hF : (Scheme.Modules.pullbackComp (h ≫ g) f).inv.app F ≫
      (Scheme.Modules.pullbackComp h g).inv.app ((Scheme.Modules.pullback f).obj F) ≫
      (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app F) ≫
      (Scheme.Modules.pullbackComp h (g ≫ f)).hom.app F =
    (Scheme.Modules.pullbackCongr (Category.assoc h g f)).hom.app F := by
    rw [modulePullback_assoc_hom h g f F]
    simp only [Iso.inv_hom_id_app_assoc]
  apply (cancel_mono ((Scheme.Modules.pullbackComp h (g ≫ f)).hom.app F)).mp
  simp only [pullback_app, Category.assoc, Iso.inv_hom_id_app,
    CategoryTheory.Category.comp_id]
  rw [hF, η.congr_app (Category.assoc h g f)]
  simp only [Category.assoc]
  rw [← modulePullback_assoc_hom h g f E]

end SheafNaturalMap

end SHIGURE.PolynomialRealizations
