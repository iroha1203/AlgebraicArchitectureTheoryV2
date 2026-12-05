import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ModuleSheafTopSections
import Formal.SHIGURE.Part2.Families.SchemeTensorPullback

/-! # Independent natural maps on all test schemes

A point is a section of the actual pulled-back module sheaf. The natural
map has no coefficient, chosen basis, polynomial presentation, or recovery
field. Boundedness is imposed separately by generic affine coefficients.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent Opposite

variable {X : Scheme.{u}}

/-- An actual module-valued point on an arbitrary test scheme. -/
abbrev ModulePoint (E : X.Modules) {T : Scheme.{u}} (g : T ⟶ X) :=
  unitModule T ⟶ (Scheme.Modules.pullback g).obj E

/-- Pull back the actual section, retaining the canonical unit and composition comparisons. -/
def modulePointPullback {T T' : Scheme.{u}} (g : T ⟶ X) (f : T' ⟶ T)
    (E : X.Modules) (x : ModulePoint E g) : ModulePoint E (f ≫ g) :=
  (RealizationFamilies.unitModulePullbackIso f).inv ≫
    (Scheme.Modules.pullback f).map x ≫
      (Scheme.Modules.pullbackComp f g).hom.app E

/-- An independently supplied map on every test scheme, natural under every test morphism. -/
structure SheafNaturalMap (E F : X.Modules) where
  app (T : Scheme.{u}) (g : T ⟶ X) : ModulePoint E g → ModulePoint F g
  naturality {T T' : Scheme.{u}} (g : T ⟶ X) (f : T' ⟶ T) (x : ModulePoint E g) :
    modulePointPullback g f F (app T g x) =
      app T' (f ≫ g) (modulePointPullback g f E x)

namespace SheafNaturalMap

/-- All original test-scheme values determine the independent natural family. -/
@[ext] theorem ext {E F : X.Modules} {a b : SheafNaturalMap E F}
    (h : ∀ (T : Scheme.{u}) (g : T ⟶ X) (x : ModulePoint E g), a.app T g x = b.app T g x) :
    a = b := by
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      have e : a = b := by funext T g x; exact h T g x
      cases e
      rfl

/-- The original points supply the independent identity family. -/
def identity (E : X.Modules) : SheafNaturalMap E E where
  app _ _ x := x
  naturality _ _ _ := rfl

/-- Composition uses the independently given values on every original test. -/
def comp {E F G : X.Modules} (a : SheafNaturalMap E F) (b : SheafNaturalMap F G) :
    SheafNaturalMap E G where
  app T g x := b.app T g (a.app T g x)
  naturality g f x := by rw [b.naturality, a.naturality]

/-- Each actual sheaf-module map gives the same map on all pulled-back sections. -/
def ofModuleHom {E F : X.Modules} (h : E ⟶ F) : SheafNaturalMap E F where
  app _ g x := x ≫ (Scheme.Modules.pullback g).map h
  naturality g f x := by
    dsimp only [modulePointPullback]
    rw [Functor.map_comp]
    simpa only [Functor.comp_map, Category.assoc] using
      congrArg (fun k => (RealizationFamilies.unitModulePullbackIso f).inv ≫
        (Scheme.Modules.pullback f).map x ≫ k)
          ((Scheme.Modules.pullbackComp f g).hom.naturality h)

/-- The native actual module map retains its original evaluation on every test. -/
@[simp] theorem ofModuleHom_app {E F : X.Modules} (h : E ⟶ F)
    (T : Scheme.{u}) (g : T ⟶ X) (x : ModulePoint E g) :
    (ofModuleHom h).app T g x = x ≫ (Scheme.Modules.pullback g).map h := rfl

/-- Native identity agrees as a whole family with the independent identity. -/
theorem ofModuleHom_id (E : X.Modules) : ofModuleHom (𝟙 E) = identity E := by
  apply ext
  intro T g x
  exact (congrArg (fun h => x ≫ h) ((Scheme.Modules.pullback g).map_id E)).trans (Category.comp_id x)

/-- Actual composition agrees as a whole family on every test scheme. -/
theorem ofModuleHom_comp {E F G : X.Modules} (h : E ⟶ F) (k : F ⟶ G) :
    ofModuleHom (h ≫ k) = (ofModuleHom h).comp (ofModuleHom k) := by
  apply ext
  intro T g x
  exact (congrArg (fun h => x ≫ h) ((Scheme.Modules.pullback g).map_comp h k)).trans
    (Category.assoc x _ _).symm

end SheafNaturalMap
/-- Pull an actual point along a slice morphism, retaining its actual
base-map triangle through the canonical pullback equality comparison. -/
def modulePointPullbackOver {T T' : Scheme.{u}} {g : T ⟶ X} {g' : T' ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (E : X.Modules) (x : ModulePoint E g) : ModulePoint E g' :=
  modulePointPullback g t.left E x ≫ (Scheme.Modules.pullbackCongr (Over.w t)).hom.app E

/-- Independent natural maps commute with actual slice test morphisms,
including the equality comparison for their base triangles. -/
theorem SheafNaturalMap.naturality_over {E F : X.Modules} (η : SheafNaturalMap E F)
    {T T' : Scheme.{u}} {g : T ⟶ X} {g' : T' ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (x : ModulePoint E g) :
    modulePointPullbackOver t F (η.app T g x) =
      η.app T' g' (modulePointPullbackOver t E x) := by
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective t
  change T' ⟶ T at f
  change f ≫ g = g' at hf
  subst g'
  simpa only [modulePointPullbackOver, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.comp_id] using η.naturality g f x

/-- A genuine module-valued point is read as the actual top-open section
of the pulled-back sheaf, using the existing unit-Hom equivalence. -/
def modulePointTopEquiv (E : X.Modules) {T : Scheme.{u}} (g : T ⟶ X) :
    ModulePoint E g ≃ ((Scheme.Modules.pullback g).obj E).val.obj (op ⊤) :=
  ((Scheme.Modules.pullback g).obj E).unitHomEquiv.trans
    (moduleSectionsTopEquiv ((Scheme.Modules.pullback g).obj E))

/-- Reading a point evaluates its original structure-module morphism on one. -/
@[simp] theorem modulePointTopEquiv_apply (E : X.Modules) {T : Scheme.{u}} (g : T ⟶ X)
    (x : ModulePoint E g) :
    modulePointTopEquiv E g x = x.val.app (op ⊤) (1 : Γ(T, ⊤)) := by
  change (((Scheme.Modules.pullback g).obj E).unitHomEquiv x).val (op ⊤) = _
  exact SheafOfModules.unitHomEquiv_apply_coe _ x (op ⊤)

/-- Pulling back an actual unit-valued point evaluates on the top open by the original adjunction unit.
This normalization needs no affine, free or quasi-coherent hypothesis. -/
theorem unitPointPullback_top {Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (x : unitModule X ⟶ M) :
    ((RealizationFamilies.unitModulePullbackIso f).inv ≫
      (Scheme.Modules.pullback f).map x).val.app (op ⊤) (1 : Γ(Y, ⊤)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤)
        (x.val.app (op ⊤) (1 : Γ(X, ⊤))) := by
  have hu : SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward f).map (RealizationFamilies.unitModulePullbackIso f).inv =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (unitModule X) := by
    rw [← RealizationFamilies.unitModulePullbackIso_homEquiv f, Adjunction.homEquiv_unit,
      Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    exact CategoryTheory.Category.comp_id _
  have h : SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward f).map
        ((RealizationFamilies.unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map x) =
      x ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M := by
    rw [Functor.map_comp, ← Category.assoc, hu]
    exact ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality x).symm
  have ht := congrArg (fun k => k.val.app (op ⊤) (1 : Γ(X, ⊤))) h
  change ((RealizationFamilies.unitModulePullbackIso f).inv ≫
      (Scheme.Modules.pullback f).map x).val.app (op ⊤) ((f.app ⊤) 1) = _ at ht
  rw [map_one] at ht
  exact ht


end SHIGURE.PolynomialRealizations
