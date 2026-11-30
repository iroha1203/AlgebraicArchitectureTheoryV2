import Formal.SHIGURE.Part2.MinimalScheme.HomBundleNaturality
import Formal.SHIGURE.Part2.Families.SchemeRealizations
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# The affine scheme of actual realization isomorphisms

For realizations over a common coefficient-base map, two Hom bundles
parametrize actual maps in both directions. Their actual inverse and
primitive-preservation equations generate a closed subscheme.

## Implementation notes

Every operation and quantity label contributes its own equation; the
label families are arbitrary small types. The ambient carriers, tensor
products, residual maps, closed ideal, and test-scheme pullbacks are actual
module sheaves. The target is the existing category's isomorphism type.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent SHIGURE.MinimalScheme

noncomputable section

universe u

variable {X Y Z : Scheme.{u}} {sig : Signature.{u}}

/-- The two actual carrier-map families underlying a proposed structure isomorphism. -/
abbrev CarrierMapPair (E F : SchemeTensorStructure X sig) :=
  (∀ s, E.carrier s ⟶ F.carrier s) × (∀ s, F.carrier s ⟶ E.carrier s)

/-- Each inverse and each primitive-preservation equation has its original typed label. -/
inductive IsoEquation (sig : Signature.{u}) : Type u
  | leftInverse (s : sig.SortType)
  | rightInverse (s : sig.SortType)
  | totalForward (o : sig.Total)
  | totalBackward (o : sig.Total)
  | quantityForward (q : sig.Quantity)
  | quantityBackward (q : sig.Quantity)

/-- The actual source module of each isomorphism equation. -/
def isoEquationSource (E F : SchemeTensorStructure X sig) : IsoEquation sig → X.Modules
  | .leftInverse s => E.carrier s
  | .rightInverse s => F.carrier s
  | .totalForward o => tensorModules E.carrier (sig.totalArity o).inputs
  | .totalBackward o => tensorModules F.carrier (sig.totalArity o).inputs
  | .quantityForward q => tensorModules E.carrier (sig.quantityArity q).inputs
  | .quantityBackward q => tensorModules F.carrier (sig.quantityArity q).inputs

/-- The actual target module of each isomorphism equation. -/
def isoEquationTarget (E F : SchemeTensorStructure X sig) : IsoEquation sig → X.Modules
  | .leftInverse s => E.carrier s
  | .rightInverse s => F.carrier s
  | .totalForward o => F.carrier (sig.totalArity o).output
  | .totalBackward o => E.carrier (sig.totalArity o).output
  | .quantityForward q => F.carrier (sig.quantityArity q).output
  | .quantityBackward q => E.carrier (sig.quantityArity q).output

/-- The actual inverse and primitive-preservation residual morphisms. -/
def isoEquationMap (E F : SchemeTensorStructure X sig) (p : CarrierMapPair E F) :
    ∀ i, isoEquationSource E F i ⟶ isoEquationTarget E F i
  | .leftInverse s => p.1 s ≫ p.2 s - 𝟙 _
  | .rightInverse s => p.2 s ≫ p.1 s - 𝟙 _
  | .totalForward o => E.total o ≫ p.1 _ - tensorModulesMap p.1 _ ≫ F.total o
  | .totalBackward o => F.total o ≫ p.2 _ - tensorModulesMap p.2 _ ≫ E.total o
  | .quantityForward q => E.quantity q ≫ p.1 _ - tensorModulesMap p.1 _ ≫ F.quantity q
  | .quantityBackward q => F.quantity q ≫ p.2 _ - tensorModulesMap p.2 _ ≫ E.quantity q

/-- An actual structure isomorphism supplies its original carrier maps and inverse maps. -/
def isoCarrierPair {E F : SchemeTensorStructure X sig} (e : E ≅ F) : CarrierMapPair E F :=
  ⟨e.hom.onSort, e.inv.onSort⟩

/-- The existing categorical isomorphism satisfies all actual typed residual equations. -/
theorem isoCarrierPair_equations {E F : SchemeTensorStructure X sig} (e : E ≅ F) :
    ∀ i, isoEquationMap E F (isoCarrierPair e) i = 0 := by
  intro i
  cases i with
  | leftInverse s =>
    apply sub_eq_zero.mpr
    exact congrArg (fun m : E ⟶ E => m.onSort s) e.hom_inv_id
  | rightInverse s =>
    apply sub_eq_zero.mpr
    exact congrArg (fun m : F ⟶ F => m.onSort s) e.inv_hom_id
  | totalForward o => exact sub_eq_zero.mpr (e.hom.preservesTotal o)
  | totalBackward o => exact sub_eq_zero.mpr (e.inv.preservesTotal o)
  | quantityForward q => exact sub_eq_zero.mpr (e.hom.preservesQuantity q)
  | quantityBackward q => exact sub_eq_zero.mpr (e.inv.preservesQuantity q)

/-- Zero actual residuals construct the existing structure-preserving isomorphism. -/
def structureIsoOfEquations {E F : SchemeTensorStructure X sig} (p : CarrierMapPair E F)
    (h : ∀ i, isoEquationMap E F p i = 0) : E ≅ F where
  hom :=
    { onSort := p.1
      preservesTotal o := sub_eq_zero.mp (h (.totalForward o))
      preservesQuantity q := sub_eq_zero.mp (h (.quantityForward q)) }
  inv :=
    { onSort := p.2
      preservesTotal o := sub_eq_zero.mp (h (.totalBackward o))
      preservesQuantity q := sub_eq_zero.mp (h (.quantityBackward q)) }
  hom_inv_id := SchemeTensorStructure.Hom.ext (fun s => sub_eq_zero.mp (h (.leftInverse s)))
  inv_hom_id := SchemeTensorStructure.Hom.ext (fun s => sub_eq_zero.mp (h (.rightInverse s)))

/-- The complete typed equation set is equivalent to actual structure isomorphisms, with both carrier directions retained. -/
def carrierEquationsEquivIso (E F : SchemeTensorStructure X sig) :
    {p : CarrierMapPair E F // ∀ i, isoEquationMap E F p i = 0} ≃ (E ≅ F) where
  toFun p := structureIsoOfEquations p.val p.property
  invFun e := ⟨isoCarrierPair e, isoCarrierPair_equations e⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv e := by apply Iso.ext; apply SchemeTensorStructure.Hom.ext; intro s; rfl

/-- The structure module is finite locally free, including for nullary operation equations. -/
private theorem unit_finiteLocallyFree (X : Scheme.{u}) : IsFiniteLocallyFreeModule (unitModule X) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  refine ⟨ModuleCat.of Γ(X, U.1) Γ(X, U.1),
    CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr ⟨inferInstance, inferInstance⟩, ⟨?_⟩⟩
  exact tildeSelf ≪≫ (unitModulePullbackIso U.property.fromSpec).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app (unitModule X)).symm

/-- Every finite input tensor of finite locally free carriers is finite locally free. -/
private theorem tensorModules_finiteLocallyFree {S : Type u} (E : S → X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (ss : List S) :
    IsFiniteLocallyFreeModule (tensorModules E ss) := by
  induction ss with
  | nil => exact unit_finiteLocallyFree X
  | cons s ss ih => exact tensorModule_finiteLocallyFree (hE s) ih

/-- All typed residual sources are actual finite locally free module sheaves. -/
theorem isoEquationSource_finiteLocallyFree (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) :
    ∀ i, IsFiniteLocallyFreeModule (isoEquationSource E F i) := by
  intro i
  cases i with
  | leftInverse s => exact hE s
  | rightInverse s => exact hF s
  | totalForward o => exact tensorModules_finiteLocallyFree E.carrier hE _
  | totalBackward o => exact tensorModules_finiteLocallyFree F.carrier hF _
  | quantityForward q => exact tensorModules_finiteLocallyFree E.carrier hE _
  | quantityBackward q => exact tensorModules_finiteLocallyFree F.carrier hF _

/-- All typed residual targets are actual finite locally free module sheaves. -/
theorem isoEquationTarget_finiteLocallyFree (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) :
    ∀ i, IsFiniteLocallyFreeModule (isoEquationTarget E F i) := by
  intro i
  cases i with
  | leftInverse s => exact hE s
  | rightInverse s => exact hF s
  | totalForward o => exact hF _
  | totalBackward o => exact hE _
  | quantityForward q => exact hF _
  | quantityBackward q => exact hE _

/-- Actual pullback of an arbitrary finite-locally-free primitive structure. -/
def pullStructure (g : Y ⟶ X) (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) : SchemeTensorStructure Y sig :=
  (schemeStructurePullback g ⟨E, fun s => (hE s).quasiCoherent⟩).obj

/-- The raw parameter scheme is the actual product of the two opposite Hom bundles. -/
def carrierPairScheme (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) : Over X :=
  moduleHomBundle E.carrier F.carrier hE hF ⨯ moduleHomBundle F.carrier E.carrier hF hE

/-- Maps into the raw product scheme classify both original carrier-map directions. -/
def carrierPairSchemePoints (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (g : Y ⟶ X) :
    (Over.mk g ⟶ carrierPairScheme E F hE hF) ≃
      CarrierMapPair (pullStructure g E hE) (pullStructure g F hF) where
  toFun a := ⟨moduleHomBundleHomEquiv E.carrier F.carrier hE hF g (a ≫ prod.fst),
    moduleHomBundleHomEquiv F.carrier E.carrier hF hE g (a ≫ prod.snd)⟩
  invFun p := prod.lift
    ((moduleHomBundleHomEquiv E.carrier F.carrier hE hF g).symm p.1)
    ((moduleHomBundleHomEquiv F.carrier E.carrier hF hE g).symm p.2)
  left_inv a := by
    apply prod.hom_ext
    · simp only [prod.lift_fst, Equiv.symm_apply_apply]
    · simp only [prod.lift_snd, Equiv.symm_apply_apply]
  right_inv p := by
    apply Prod.ext
    · simp only [prod.lift_fst, Equiv.apply_symm_apply]
    · simp only [prod.lift_snd, Equiv.apply_symm_apply]

/-- The raw parameter scheme has actual universal maps in both directions. -/
def universalCarrierPair (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) :
    CarrierMapPair (pullStructure (carrierPairScheme E F hE hF).hom E hE)
      (pullStructure (carrierPairScheme E F hE hF).hom F hF) :=
  carrierPairSchemePoints E F hE hF (carrierPairScheme E F hE hF).hom
    (Over.homMk (𝟙 _) (Category.id_comp _))

/-- The raw parameter scheme is affine over the fixed test base. -/
theorem carrierPairScheme_affine (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) :
    IsAffineHom (carrierPairScheme E F hE hF).hom := by
  let A := moduleHomBundle E.carrier F.carrier hE hF
  let B := moduleHomBundle F.carrier E.carrier hF hE
  haveI : IsAffineHom A.hom := inferInstanceAs
    (IsAffineHom (SymmetricAlgebraSheaf.quasiCoherentAlgebra _ _).projection)
  haveI : IsAffineHom B.hom := inferInstanceAs
    (IsAffineHom (SymmetricAlgebraSheaf.quasiCoherentAlgebra _ _).projection)
  haveI : IsAffineHom (pullback.fst A.hom B.hom) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffineHom (prod.fst : A ⨯ B ⟶ A).left := by
    rw [← Over.prodLeftIsoPullback_hom_fst A B]
    infer_instance
  have eq : (A ⨯ B).hom = (prod.fst : A ⨯ B ⟶ A).left ≫ A.hom := (Over.w prod.fst).symm
  change IsAffineHom (A ⨯ B).hom
  rw [eq]
  infer_instance

/-- The actual inverse and preservation equations cut out a closed subscheme of the raw Hom product. -/
def structureIsoClosedSpace (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) : Over (carrierPairScheme E F hE hF).left :=
  moduleMapFamilyZeroSpace
    (isoEquationSource (pullStructure _ E hE) (pullStructure _ F hF))
    (isoEquationTarget (pullStructure _ E hE) (pullStructure _ F hF))
    (isoEquationSource_finiteLocallyFree _ _ (fun s => (hE s).pullback) (fun s => (hF s).pullback))
    (isoEquationTarget_finiteLocallyFree _ _ (fun s => (hE s).pullback) (fun s => (hF s).pullback))
    (isoEquationMap _ _ (universalCarrierPair E F hE hF))

/-- The structure-isomorphism scheme lies over the original fixed base. -/
def structureIsoScheme (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) : Over X :=
  Over.mk ((structureIsoClosedSpace E F hE hF).hom ≫ (carrierPairScheme E F hE hF).hom)

/-- The actual structure-isomorphism scheme is affine over its fixed base. -/
theorem structureIsoScheme_affine (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) :
    IsAffineHom (structureIsoScheme E F hE hF).hom := by
  haveI := carrierPairScheme_affine E F hE hF
  haveI : IsClosedImmersion (structureIsoClosedSpace E F hE hF).hom :=
    moduleMapFamilyZeroSpace_closed _ _ _ _ _
  change IsAffineHom ((structureIsoClosedSpace E F hE hF).hom ≫ _)
  infer_instance

/-- Actual sheaf pullback acts on both raw carrier-map directions. -/
def pullCarrierPair (g : Y ⟶ X) {E F : SchemeTensorStructure X sig}
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (p : CarrierMapPair E F) :
    CarrierMapPair (pullStructure g E hE) (pullStructure g F hF) :=
  ⟨fun s => (Scheme.Modules.pullback g).map (p.1 s),
    fun s => (Scheme.Modules.pullback g).map (p.2 s)⟩

/-- Precomposition by an actual isomorphism detects the zero morphism. -/
private theorem zero_iff_iso_precomp {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B D : C} (e : A ≅ B) (a : B ⟶ D) : a = 0 ↔ e.hom ≫ a = 0 := by
  constructor
  · intro h; rw [h, Limits.comp_zero]
  · intro h
    apply (cancel_epi e.hom).mp
    simpa only [Limits.comp_zero] using h

/-- Pullback of a primitive-preservation residual is its actual residual on pulled sheaves, through the finite-tensor comparison. -/
private theorem primitiveResidual_pullback {S : Type u} (g : Y ⟶ X)
    (E F : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s))
    (hF : ∀ s, IsQuasiCoherentModule (F s)) (m : ∀ s, E s ⟶ F s)
    (ss : List S) (t : S) (a : tensorModules E ss ⟶ E t) (b : tensorModules F ss ⟶ F t) :
    (tensorModulesPullbackIso g E hE ss).inv ≫
      (Scheme.Modules.pullback g).map (a ≫ m t - tensorModulesMap m ss ≫ b) =
      ((tensorModulesPullbackIso g E hE ss).inv ≫ (Scheme.Modules.pullback g).map a) ≫
        (Scheme.Modules.pullback g).map (m t) -
      tensorModulesMap (fun s => (Scheme.Modules.pullback g).map (m s)) ss ≫
        ((tensorModulesPullbackIso g F hF ss).inv ≫ (Scheme.Modules.pullback g).map b) := by
  let L := Scheme.Modules.pullback g
  let eE := tensorModulesPullbackIso g E hE ss
  let eF := tensorModulesPullbackIso g F hF ss
  have natural : eE.inv ≫ L.map (tensorModulesMap m ss) =
      tensorModulesMap (fun s => L.map (m s)) ss ≫ eF.inv := by
    apply (cancel_mono eF.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [tensorModulesPullbackIso_naturality g hE hF m ss]
    change eE.inv ≫ eE.hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
  simp only [Functor.map_sub, Functor.map_comp, Preadditive.comp_sub, Category.assoc]
  congr 1
  exact congrArg (fun f => f ≫ L.map b) natural

/-- Pulling back the original equation maps is equivalent to imposing all inverse and primitive equations on the actual pulled pair. -/
theorem isoEquationMap_pullback_zero_iff (g : Y ⟶ X) (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (p : CarrierMapPair E F) :
    (∀ i, (Scheme.Modules.pullback g).map (isoEquationMap E F p i) = 0) ↔
      ∀ i, isoEquationMap (pullStructure g E hE) (pullStructure g F hF)
        (pullCarrierPair g hE hF p) i = 0 := by
  apply forall_congr'
  intro i
  cases i with
  | leftInverse s =>
    change (Scheme.Modules.pullback g).map (p.1 s ≫ p.2 s - 𝟙 _) = 0 ↔ _
    rw [Functor.map_sub, Functor.map_comp]
    exact Iff.of_eq (congrArg (fun z =>
      (Scheme.Modules.pullback g).map (p.1 s) ≫ (Scheme.Modules.pullback g).map (p.2 s) - z = 0)
      ((Scheme.Modules.pullback g).map_id (E.carrier s)))
  | rightInverse s =>
    change (Scheme.Modules.pullback g).map (p.2 s ≫ p.1 s - 𝟙 _) = 0 ↔ _
    rw [Functor.map_sub, Functor.map_comp]
    exact Iff.of_eq (congrArg (fun z =>
      (Scheme.Modules.pullback g).map (p.2 s) ≫ (Scheme.Modules.pullback g).map (p.1 s) - z = 0)
      ((Scheme.Modules.pullback g).map_id (F.carrier s)))
  | totalForward o =>
    simp only [isoEquationMap]
    exact (zero_iff_iso_precomp (tensorModulesPullbackIso g E.carrier
      (fun s => (hE s).quasiCoherent) (sig.totalArity o).inputs).symm _).trans
      (by simp only [Iso.symm_hom]; rw [primitiveResidual_pullback]; rfl)
  | totalBackward o =>
    simp only [isoEquationMap]
    exact (zero_iff_iso_precomp (tensorModulesPullbackIso g F.carrier
      (fun s => (hF s).quasiCoherent) (sig.totalArity o).inputs).symm _).trans
      (by simp only [Iso.symm_hom]; rw [primitiveResidual_pullback]; rfl)
  | quantityForward q =>
    simp only [isoEquationMap]
    exact (zero_iff_iso_precomp (tensorModulesPullbackIso g E.carrier
      (fun s => (hE s).quasiCoherent) (sig.quantityArity q).inputs).symm _).trans
      (by simp only [Iso.symm_hom]; rw [primitiveResidual_pullback]; rfl)
  | quantityBackward q =>
    simp only [isoEquationMap]
    exact (zero_iff_iso_precomp (tensorModulesPullbackIso g F.carrier
      (fun s => (hF s).quasiCoherent) (sig.quantityArity q).inputs).symm _).trans
      (by simp only [Iso.symm_hom]; rw [primitiveResidual_pullback]; rfl)

/-- Forgetting quasi-coherence retains the original actual structure isomorphism. -/
private def forgetQuasiCoherentIso {A B : QuasiCoherentSchemeTensorStructure X sig} (e : A ≅ B) :
    A.obj ≅ B.obj :=
  (ObjectProperty.ι (fun A : SchemeTensorStructure X sig =>
    ∀ s, IsQuasiCoherentModule (A.carrier s))).mapIso e

/-- Actual structure pullback composes through the existing canonical module comparison. -/
def pullStructureCompIso (g : Y ⟶ X) (f : Z ⟶ Y) (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) :
    pullStructure f (pullStructure g E hE) (fun s => (hE s).pullback) ≅
      pullStructure (f ≫ g) E hE :=
  forgetQuasiCoherentIso ((schemeStructurePullbackComp g f).app ⟨E, fun s => (hE s).quasiCoherent⟩)

/-- The composition comparison's carrier is the existing canonical module comparison. -/
private theorem pullStructureCompIso_onSort (g : Y ⟶ X) (f : Z ⟶ Y)
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (s) :
    (pullStructureCompIso g f E hE).hom.onSort s =
      (Scheme.Modules.pullbackComp f g).hom.app (E.carrier s) :=
  schemeStructurePullbackComp_onSort g f ⟨E, fun s => (hE s).quasiCoherent⟩ s

/-- A structure isomorphism's inverse carrier is determined by its forward carrier. -/
private theorem structureIso_inv_onSort_of_hom {E F : SchemeTensorStructure X sig}
    (e : E ≅ F) (s) (c : E.carrier s ≅ F.carrier s) (h : e.hom.onSort s = c.hom) :
    e.inv.onSort s = c.inv := by
  apply (cancel_mono c.hom).mp
  have eq := congrArg (fun m : F ⟶ F => m.onSort s) e.inv_hom_id
  change e.inv.onSort s ≫ e.hom.onSort s = 𝟙 _ at eq
  rw [h] at eq
  exact eq.trans c.inv_hom_id.symm

/-- The inverse composition comparison is the inverse of the same actual module comparison. -/
private theorem pullStructureCompIso_inv_onSort (g : Y ⟶ X) (f : Z ⟶ Y)
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (s) :
    (pullStructureCompIso g f E hE).inv.onSort s =
      (Scheme.Modules.pullbackComp f g).inv.app (E.carrier s) :=
  structureIso_inv_onSort_of_hom (pullStructureCompIso g f E hE) s
    ((Scheme.Modules.pullbackComp f g).app (E.carrier s)) (pullStructureCompIso_onSort g f E hE s)

/-- Equality of scheme maps gives the actual equality transport of pulled primitive structures. -/
def pullStructureCongrIso {g g' : Y ⟶ X} (e : g = g') (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) :
    pullStructure g E hE ≅ pullStructure g' E hE :=
  eqToIso (congrArg (fun f => pullStructure f E hE) e)

/-- Equality transport of primitive structures reads the induced equality on each carrier. -/
private theorem structureEqToIso_onSort {E F : SchemeTensorStructure X sig} (h : E = F) (s) :
    (eqToIso h).hom.onSort s = eqToHom (congrArg (fun A => A.carrier s) h) := by
  subst F
  rfl

/-- The inverse equality transport reads the inverse carrier equality. -/
private theorem structureEqToIso_inv_onSort {E F : SchemeTensorStructure X sig} (h : E = F) (s) :
    (eqToIso h).inv.onSort s = eqToHom (congrArg (fun A => A.carrier s) h.symm) := by
  subst F
  rfl

/-- The equality transport on a carrier is precisely mathlib's canonical pullback equality comparison. -/
@[simp] theorem pullStructureCongrIso_onSort {g g' : Y ⟶ X} (e : g = g')
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (s) :
    (pullStructureCongrIso e E hE).hom.onSort s =
      (Scheme.Modules.pullbackCongr e).hom.app (E.carrier s) := by
  rw [pullStructureCongrIso, structureEqToIso_onSort]
  change eqToHom (congrArg (fun f => (Scheme.Modules.pullback f).obj (E.carrier s)) e) = _
  subst g'
  rfl

/-- The inverse equality transport also retains the canonical actual carrier comparison. -/
@[simp] theorem pullStructureCongrIso_inv_onSort {g g' : Y ⟶ X} (e : g = g')
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (s) :
    (pullStructureCongrIso e E hE).inv.onSort s =
      (Scheme.Modules.pullbackCongr e).inv.app (E.carrier s) := by
  rw [pullStructureCongrIso, structureEqToIso_inv_onSort]
  change eqToHom (congrArg (fun f => (Scheme.Modules.pullback f).obj (E.carrier s)) e.symm) = _
  subst g'
  rfl

/-- Composition of abstract structure isomorphisms composes the actual forward carrier maps. -/
private theorem structureIso_trans_onSort {A B C : SchemeTensorStructure X sig}
    (e : A ≅ B) (f : B ≅ C) (s) : (e ≪≫ f).hom.onSort s = e.hom.onSort s ≫ f.hom.onSort s := rfl

/-- Inverse composition of abstract structure isomorphisms reverses the carrier-map order. -/
private theorem structureIso_trans_inv_onSort {A B C : SchemeTensorStructure X sig}
    (e : A ≅ B) (f : B ≅ C) (s) : (e ≪≫ f).inv.onSort s = f.inv.onSort s ≫ e.inv.onSort s := rfl

/-- Replace the carrier presentation of an already constructed structure isomorphism by equal actual module isomorphisms. -/
private def structureIsoWithCarriers {A B : SchemeTensorStructure X sig} (e : A ≅ B)
    (c : ∀ s, A.carrier s ≅ B.carrier s) (h : ∀ s, e.hom.onSort s = (c s).hom) : A ≅ B := by
  have hh : e.hom.onSort = fun s => (c s).hom := funext h
  have hi : e.inv.onSort = fun s => (c s).inv :=
    funext (fun s => structureIso_inv_onSort_of_hom e s (c s) (h s))
  exact
    { hom :=
        { onSort := fun s => (c s).hom
          preservesTotal o := by simpa only [hh] using e.hom.preservesTotal o
          preservesQuantity q := by simpa only [hh] using e.hom.preservesQuantity q }
      inv :=
        { onSort := fun s => (c s).inv
          preservesTotal o := by simpa only [hi] using e.inv.preservesTotal o
          preservesQuantity q := by simpa only [hi] using e.inv.preservesQuantity q }
      hom_inv_id := SchemeTensorStructure.Hom.ext (fun s => (c s).hom_inv_id)
      inv_hom_id := SchemeTensorStructure.Hom.ext (fun s => (c s).inv_hom_id) }

/-- Compose structure isomorphisms with prescribed carrier isomorphisms.
Keeping the two comparisons separate makes both coordinate formulas reduce directly. -/
private def composeWithCarriers {A B C : SchemeTensorStructure X sig}
    (e : A ≅ B) (f : B ≅ C) (c : ∀ s, A.carrier s ≅ B.carrier s)
    (d : ∀ s, B.carrier s ≅ C.carrier s)
    (he : ∀ s, e.hom.onSort s = (c s).hom) (hf : ∀ s, f.hom.onSort s = (d s).hom) : A ≅ C :=
  structureIsoWithCarriers (e ≪≫ f) (fun s => c s ≪≫ d s) (fun s =>
    (structureIso_trans_onSort e f s).trans (congrArg₂ (· ≫ ·) (he s) (hf s)))

/-- Normalize the structure comparison of a triangle with explicitly specified scheme maps. -/
private def structureTriangleIso (f : Y ⟶ X) (a : Z ⟶ Y) (g : Z ⟶ X) (w : a ≫ f = g)
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) :
    pullStructure a (pullStructure f E hE) (fun s => (hE s).pullback) ≅ pullStructure g E hE :=
  composeWithCarriers (pullStructureCompIso f a E hE) (pullStructureCongrIso w E hE)
    (fun s => (Scheme.Modules.pullbackComp a f).app (E.carrier s))
    (fun s => (Scheme.Modules.pullbackCongr w).app (E.carrier s))
    (pullStructureCompIso_onSort f a E hE) (pullStructureCongrIso_onSort w E hE)

/-- The forward map on a sort is the composite of the two given module comparisons. -/
private theorem structureTriangleIso_hom (f : Y ⟶ X) (a : Z ⟶ Y) (g : Z ⟶ X) (w : a ≫ f = g)
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (s) :
    (structureTriangleIso f a g w E hE).hom.onSort s =
      (Scheme.Modules.pullbackComp a f).hom.app (E.carrier s) ≫
        (Scheme.Modules.pullbackCongr w).hom.app (E.carrier s) := rfl

/-- The inverse map on a sort uses the inverse comparisons in reverse order. -/
private theorem structureTriangleIso_inv (f : Y ⟶ X) (a : Z ⟶ Y) (g : Z ⟶ X) (w : a ≫ f = g)
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (s) :
    (structureTriangleIso f a g w E hE).inv.onSort s =
      (Scheme.Modules.pullbackCongr w).inv.app (E.carrier s) ≫
        (Scheme.Modules.pullbackComp a f).inv.app (E.carrier s) := rfl

/-- A slice triangle identifies the iterated pulled primitive structure with the direct test pullback. -/
def pullStructureOverIso {g : Y ⟶ X} (A : Over X) (a : Over.mk g ⟶ A)
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) :
    pullStructure a.left (pullStructure A.hom E hE) (fun s => (hE s).pullback) ≅
      pullStructure g E hE :=
  structureTriangleIso A.hom a.left g (Over.w a) E hE

/-- The forward slice comparison uses the actual composition and equality comparisons of module pullback. -/
@[simp] theorem pullStructureOverIso_onSort {g : Y ⟶ X} (A : Over X) (a : Over.mk g ⟶ A)
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (s) :
    (pullStructureOverIso A a E hE).hom.onSort s =
      (Scheme.Modules.pullbackComp a.left A.hom).hom.app (E.carrier s) ≫
        (Scheme.Modules.pullbackCongr (Over.w a)).hom.app (E.carrier s) :=
  structureTriangleIso_hom A.hom a.left g (Over.w a) E hE s

/-- The inverse slice comparison uses the actual inverse equality and composition comparisons. -/
@[simp] theorem pullStructureOverIso_inv_onSort {g : Y ⟶ X} (A : Over X) (a : Over.mk g ⟶ A)
    (E : SchemeTensorStructure X sig) (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (s) :
    (pullStructureOverIso A a E hE).inv.onSort s =
      (Scheme.Modules.pullbackCongr (Over.w a)).inv.app (E.carrier s) ≫
        (Scheme.Modules.pullbackComp a.left A.hom).inv.app (E.carrier s) :=
  structureTriangleIso_inv A.hom a.left g (Over.w a) E hE s

/-- Transport both actual carrier-map directions through actual primitive-structure isomorphisms. -/
def transportCarrierPair {E F E' F' : SchemeTensorStructure X sig}
    (eE : E ≅ E') (eF : F ≅ F') (p : CarrierMapPair E F) : CarrierMapPair E' F' :=
  ⟨fun s => eE.inv.onSort s ≫ p.1 s ≫ eF.hom.onSort s,
    fun s => eF.inv.onSort s ≫ p.2 s ≫ eE.hom.onSort s⟩

/-- Forward and inverse carrier maps of an actual structure isomorphism cancel. -/
@[reassoc (attr := simp)] private theorem structureIso_hom_inv_onSort
    {E F : SchemeTensorStructure X sig} (e : E ≅ F) (s) :
    e.hom.onSort s ≫ e.inv.onSort s = 𝟙 _ :=
  congrArg (fun m : E ⟶ E => m.onSort s) e.hom_inv_id

/-- The inverse and forward carrier maps cancel in the other order. -/
@[reassoc (attr := simp)] private theorem structureIso_inv_hom_onSort
    {E F : SchemeTensorStructure X sig} (e : E ≅ F) (s) :
    e.inv.onSort s ≫ e.hom.onSort s = 𝟙 _ :=
  congrArg (fun m : F ⟶ F => m.onSort s) e.inv_hom_id

/-- Inverse structure transports recover the original actual pair. -/
private theorem transportCarrierPair_inverse {E F E' F' : SchemeTensorStructure X sig}
    (eE : E ≅ E') (eF : F ≅ F') (p : CarrierMapPair E F) :
    transportCarrierPair eE.symm eF.symm (transportCarrierPair eE eF p) = p := by
  apply Prod.ext <;> funext s <;>
    simp [transportCarrierPair, Category.assoc]

/-- Actual residual equations are invariant under actual primitive-structure isomorphisms. -/
theorem isoEquationMap_transport_zero_iff {E F E' F' : SchemeTensorStructure X sig}
    (eE : E ≅ E') (eF : F ≅ F') (p : CarrierMapPair E F) :
    (∀ i, isoEquationMap E' F' (transportCarrierPair eE eF p) i = 0) ↔
      ∀ i, isoEquationMap E F p i = 0 := by
  have forward {A B A' B' : SchemeTensorStructure X sig} (a : A ≅ A') (b : B ≅ B')
      (p : CarrierMapPair A B) (hp : ∀ i, isoEquationMap A B p i = 0) :
      ∀ i, isoEquationMap A' B' (transportCarrierPair a b p) i = 0 := by
    let e := structureIsoOfEquations p hp
    have pair : isoCarrierPair (a.symm ≪≫ e ≪≫ b) = transportCarrierPair a b p := by
      apply Prod.ext <;> funext s <;> simp [isoCarrierPair, transportCarrierPair, e, structureIsoOfEquations, Category.assoc]
    rw [← pair]
    exact isoCarrierPair_equations _
  constructor
  · intro h
    have h' := forward eE.symm eF.symm (transportCarrierPair eE eF p) h
    rwa [transportCarrierPair_inverse] at h'
  · exact forward eE eF p

/-- Conjugation of abstract structure isomorphisms transports precisely their two carrier families. -/
private theorem isoCarrierPair_transport {E F E' F' : SchemeTensorStructure X sig}
    (eE : E ≅ E') (eF : F ≅ F') (e : E ≅ F) :
    isoCarrierPair (eE.symm ≪≫ e ≪≫ eF) = transportCarrierPair eE eF (isoCarrierPair e) := by
  apply Prod.ext <;> funext s <;>
    simp only [isoCarrierPair, transportCarrierPair, structureIso_trans_onSort,
      structureIso_trans_inv_onSort, Iso.symm_hom, Iso.symm_inv, Category.assoc]

/-- Pull a raw carrier pair along an arbitrary slice test morphism, using the actual base triangle. -/
def pullCarrierPairOver {g : Y ⟶ X} {g' : Z ⟶ X}
    (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    (t : Over.mk g' ⟶ Over.mk g) (p : CarrierMapPair (pullStructure g E hE) (pullStructure g F hF)) :
    CarrierMapPair (pullStructure g' E hE) (pullStructure g' F hF) :=
  ⟨fun s => homMapPullbackOver t (p.1 s), fun s => homMapPullbackOver t (p.2 s)⟩

/-- Reassociate the two source and two target comparison factors around a mapped morphism. -/
private theorem map_with_comparisons {C : Type*} [Category C] {A B D K L H : C}
    (a : A ⟶ B) (b : B ⟶ D) (m : D ⟶ K) (c : K ⟶ L) (d : L ⟶ H)
    (l : A ⟶ D) (r : K ⟶ H) (hl : l = a ≫ b) (hr : r = c ≫ d) :
    a ≫ (b ≫ m ≫ c) ≫ d = l ≫ m ≫ r := by
  simp only [hl, hr, Category.assoc]

/-- Transport a module map through the inverse source and forward target slice comparisons. -/
private theorem homMapPullbackOver_frames {g : Y ⟶ X} {g' : Z ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) {M N : X.Modules}
    (m : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N)
    (l : (Scheme.Modules.pullback g').obj M ⟶
      (Scheme.Modules.pullback t.left).obj ((Scheme.Modules.pullback g).obj M))
    (r : (Scheme.Modules.pullback t.left).obj ((Scheme.Modules.pullback g).obj N) ⟶
      (Scheme.Modules.pullback g').obj N)
    (hl : l = (Scheme.Modules.pullbackCongr (Over.w t)).inv.app M ≫
      (Scheme.Modules.pullbackComp t.left g).inv.app M)
    (hr : r = (Scheme.Modules.pullbackComp t.left g).hom.app N ≫
      (Scheme.Modules.pullbackCongr (Over.w t)).hom.app N) :
    homMapPullbackOver t m = l ≫ (Scheme.Modules.pullback t.left).map m ≫ r :=
  map_with_comparisons _ _ ((Scheme.Modules.pullback t.left).map m) _ _ l r hl hr

/-- The slice pullback formula agrees with transport by the actual structure comparisons. -/
theorem pullCarrierPairOver_eq_transport {g : Y ⟶ X} {g' : Z ⟶ X}
    (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    (t : Over.mk g' ⟶ Over.mk g)
    (p : CarrierMapPair (pullStructure g E hE) (pullStructure g F hF)) :
    pullCarrierPairOver E F hE hF t p =
      transportCarrierPair (pullStructureOverIso (Over.mk g) t E hE)
        (pullStructureOverIso (Over.mk g) t F hF)
        (pullCarrierPair t.left (fun s => (hE s).pullback) (fun s => (hF s).pullback) p) := by
  apply Prod.ext
  · funext s
    exact homMapPullbackOver_frames t (M := E.carrier s) (N := F.carrier s) (p.1 s) _ _
      (pullStructureOverIso_inv_onSort (Over.mk g) t E hE s)
      (pullStructureOverIso_onSort (Over.mk g) t F hF s)
  · funext s
    exact homMapPullbackOver_frames t (M := F.carrier s) (N := E.carrier s) (p.2 s) _ _
      (pullStructureOverIso_inv_onSort (Over.mk g) t F hF s)
      (pullStructureOverIso_onSort (Over.mk g) t E hE s)

/-- The raw Hom-product correspondence is natural for every actual slice test morphism. -/
theorem carrierPairSchemePoints_precomp (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (a : Over.mk g ⟶ carrierPairScheme E F hE hF) :
    carrierPairSchemePoints E F hE hF g' (t ≫ a) =
      pullCarrierPairOver E F hE hF t (carrierPairSchemePoints E F hE hF g a) := by
  apply Prod.ext
  · change moduleHomBundleHomEquiv E.carrier F.carrier hE hF g' ((t ≫ a) ≫ prod.fst) = _
    rw [Category.assoc, moduleHomBundleHomEquiv_precomp_over]
    rfl
  · change moduleHomBundleHomEquiv F.carrier E.carrier hF hE g' ((t ≫ a) ≫ prod.snd) = _
    rw [Category.assoc, moduleHomBundleHomEquiv_precomp_over]
    rfl

/-- A natural carrier-pair classifier sends every point to the pullback of its universal pair. -/
private theorem carrierPairPoints_universal (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (A : Over X)
    (points : ∀ {Y : Scheme.{u}} (g : Y ⟶ X), (Over.mk g ⟶ A) →
      CarrierMapPair (pullStructure g E hE) (pullStructure g F hF))
    (hnat : ∀ {Y Z : Scheme.{u}} {g : Y ⟶ X} {g' : Z ⟶ X}
      (t : Over.mk g' ⟶ Over.mk g) (a : Over.mk g ⟶ A),
      points g' (t ≫ a) = pullCarrierPairOver E F hE hF t (points g a))
    (g : Y ⟶ X) (a : Over.mk g ⟶ A) :
    points g a = transportCarrierPair (pullStructureOverIso A a E hE)
      (pullStructureOverIso A a F hF)
      (pullCarrierPair a.left (fun s => (hE s).pullback) (fun s => (hF s).pullback)
        (points A.hom (Over.homMk (𝟙 _) (Category.id_comp _)))) := by
  let t : Over.mk g ⟶ Over.mk A.hom := Over.homMk a.left (Over.w a)
  let v : Over.mk A.hom ⟶ A := Over.homMk (𝟙 _) (Category.id_comp _)
  have comp : t ≫ v = a := by ext; exact Category.comp_id _
  have h := hnat t v
  rw [comp] at h
  exact h.trans (pullCarrierPairOver_eq_transport E F hE hF t (points A.hom v))

/-- Every raw test pair is the actual pullback of the raw universal pair, transported by the genuine structure-pullback comparison. -/
theorem carrierPairSchemePoints_universal (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    (g : Y ⟶ X) (a : Over.mk g ⟶ carrierPairScheme E F hE hF) :
    carrierPairSchemePoints E F hE hF g a =
      transportCarrierPair
        (pullStructureOverIso (carrierPairScheme E F hE hF) a E hE)
        (pullStructureOverIso (carrierPairScheme E F hE hF) a F hF)
        (pullCarrierPair a.left (fun s => (hE s).pullback) (fun s => (hF s).pullback)
          (universalCarrierPair E F hE hF)) :=
  carrierPairPoints_universal E F hE hF (carrierPairScheme E F hE hF)
    (fun g a => carrierPairSchemePoints E F hE hF g a)
    (fun t a => carrierPairSchemePoints_precomp E F hE hF t a) g a

/-- On every test scheme, the original closed residuals mean precisely that its classified pair is an actual structured inverse pair. -/
theorem carrierPairSchemePoints_equations_iff (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    (g : Y ⟶ X) (a : Over.mk g ⟶ carrierPairScheme E F hE hF) :
    (∀ i, (Scheme.Modules.pullback a.left).map
      (isoEquationMap (pullStructure (carrierPairScheme E F hE hF).hom E hE)
        (pullStructure (carrierPairScheme E F hE hF).hom F hF)
          (universalCarrierPair E F hE hF) i) = 0) ↔
    ∀ i, isoEquationMap (pullStructure g E hE) (pullStructure g F hF)
      (carrierPairSchemePoints E F hE hF g a) i = 0 := by
  rw [carrierPairSchemePoints_universal]
  exact (isoEquationMap_pullback_zero_iff a.left _ _
    (fun s => (hE s).pullback) (fun s => (hF s).pullback) (universalCarrierPair E F hE hF)).trans
      (isoEquationMap_transport_zero_iff _ _ _).symm

/-- For a monomorphic closed stage, maps over the original base are its unique factorizations over the ambient space. -/
private def closedPointEquivFactored (A : Over X) (C : Over A.left) [Mono C.hom] (g : Y ⟶ X) :
    (Over.mk g ⟶ Over.mk (C.hom ≫ A.hom)) ≃
      {a : Over.mk g ⟶ A // Nonempty (Over.mk a.left ⟶ C)} where
  toFun h :=
    ⟨Over.homMk (h.left ≫ C.hom) (by rw [Category.assoc]; exact Over.w h),
      ⟨Over.homMk h.left rfl⟩⟩
  invFun a :=
    let h := Classical.choice a.property
    Over.homMk h.left (by
      change h.left ≫ (C.hom ≫ A.hom) = g
      rw [← Category.assoc, Over.w h]
      exact Over.w a.val)
  left_inv h := by
    apply Over.OverMorphism.ext
    apply (cancel_mono C.hom).mp
    exact Over.w (Classical.choice
      (show Nonempty (Over.mk (h.left ≫ C.hom) ⟶ C) from ⟨Over.homMk h.left rfl⟩))
  right_inv a := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact Over.w (Classical.choice a.property)

/-- The closed residual scheme represents actual primitive-structure isomorphisms on every test scheme. -/
def structureIsoSchemePoints (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (g : Y ⟶ X) :
    (Over.mk g ⟶ structureIsoScheme E F hE hF) ≃
      (pullStructure g E hE ≅ pullStructure g F hF) := by
  let A := carrierPairScheme E F hE hF
  let C := structureIsoClosedSpace E F hE hF
  haveI : IsClosedImmersion C.hom := moduleMapFamilyZeroSpace_closed _ _ _ _ _
  let e := carrierPairSchemePoints E F hE hF g
  have conditions (a : Over.mk g ⟶ A) :
      Nonempty (Over.mk a.left ⟶ C) ↔
      ∀ i, isoEquationMap (pullStructure g E hE) (pullStructure g F hF) (e a) i = 0 := by
    exact (moduleMapFamilyZeroSpace_factor_iff _ _ _ _ _ a.left).trans
      (carrierPairSchemePoints_equations_iff E F hE hF g a)
  exact (closedPointEquivFactored A C g).trans
    ((Equiv.subtypeEquiv e conditions).trans
      (carrierEquationsEquivIso (pullStructure g E hE) (pullStructure g F hF)))

/-- The actual closed-stage inclusion, viewed over the original fixed base. -/
def structureIsoInclusion (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) :
    structureIsoScheme E F hE hF ⟶ carrierPairScheme E F hE hF :=
  Over.homMk (structureIsoClosedSpace E F hE hF).hom rfl

/-- The represented forward carrier map is exactly its raw Hom-product coordinate. -/
theorem structureIsoSchemePoints_onSort (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (g : Y ⟶ X)
    (a : Over.mk g ⟶ structureIsoScheme E F hE hF) (s) :
    (structureIsoSchemePoints E F hE hF g a).hom.onSort s =
      (carrierPairSchemePoints E F hE hF g (a ≫ structureIsoInclusion E F hE hF)).1 s := rfl

/-- The represented inverse carrier map is exactly the opposite raw Hom coordinate. -/
theorem structureIsoSchemePoints_inv_onSort (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (g : Y ⟶ X)
    (a : Over.mk g ⟶ structureIsoScheme E F hE hF) (s) :
    (structureIsoSchemePoints E F hE hF g a).inv.onSort s =
      (carrierPairSchemePoints E F hE hF g (a ≫ structureIsoInclusion E F hE hF)).2 s := rfl

/-- Actual primitive-structure isomorphisms pull back through the existing quasi-coherent structure pullback functor. -/
def pullStructureIso (g : Y ⟶ X) {E F : SchemeTensorStructure X sig}
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (e : E ≅ F) :
    pullStructure g E hE ≅ pullStructure g F hF :=
  forgetQuasiCoherentIso ((schemeStructurePullbackFunctor g).mapIso
    ((show ObjectProperty (SchemeTensorStructure X sig) from
      fun A => ∀ s, IsQuasiCoherentModule (A.carrier s)).fullyFaithfulι.preimageIso e))

/-- Actual isomorphism pullback uses the actual module pullback on each carrier map. -/
@[simp] theorem pullStructureIso_onSort (g : Y ⟶ X) {E F : SchemeTensorStructure X sig}
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (e : E ≅ F) (s) :
    (pullStructureIso g hE hF e).hom.onSort s = (Scheme.Modules.pullback g).map (e.hom.onSort s) := rfl

/-- Pull back an actual structure isomorphism between test pullbacks and retain the slice triangle. -/
def pullStructureTestIso (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : pullStructure g E hE ≅ pullStructure g F hF) :
    pullStructure g' E hE ≅ pullStructure g' F hF :=
  (pullStructureOverIso (Over.mk g) t E hE).symm ≪≫
    pullStructureIso t.left (fun s => (hE s).pullback) (fun s => (hF s).pullback) e ≪≫
      pullStructureOverIso (Over.mk g) t F hF

/-- Pullback of actual test isomorphisms agrees with pullback of both actual carrier families. -/
theorem pullStructureTestIso_carrierPair (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : pullStructure g E hE ≅ pullStructure g F hF) :
    isoCarrierPair (pullStructureTestIso E F hE hF t e) =
      pullCarrierPairOver E F hE hF t (isoCarrierPair e) := by
  have h : isoCarrierPair
      (pullStructureIso t.left (fun s => (hE s).pullback) (fun s => (hF s).pullback) e) =
      pullCarrierPair t.left (fun s => (hE s).pullback) (fun s => (hF s).pullback)
        (isoCarrierPair e) := rfl
  exact (isoCarrierPair_transport (pullStructureOverIso (Over.mk g) t E hE)
    (pullStructureOverIso (Over.mk g) t F hF) _).trans
      ((congrArg (transportCarrierPair (pullStructureOverIso (Over.mk g) t E hE)
        (pullStructureOverIso (Over.mk g) t F hF)) h).trans
          (pullCarrierPairOver_eq_transport E F hE hF t (isoCarrierPair e)).symm)

/-- The test-isomorphism pullback has the canonical actual carrier-map formula. -/
theorem pullStructureTestIso_onSort (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : pullStructure g E hE ≅ pullStructure g F hF) (s) :
    (pullStructureTestIso E F hE hF t e).hom.onSort s = homMapPullbackOver t (e.hom.onSort s) :=
  congrArg (fun p => p.1 s) (pullStructureTestIso_carrierPair E F hE hF t e)

/-- The inverse test-isomorphism has the same canonical pullback formula. -/
theorem pullStructureTestIso_inv_onSort (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : pullStructure g E hE ≅ pullStructure g F hF) (s) :
    (pullStructureTestIso E F hE hF t e).inv.onSort s = homMapPullbackOver t (e.inv.onSort s) :=
  congrArg (fun p => p.2 s) (pullStructureTestIso_carrierPair E F hE hF t e)

/-- Transported actual module maps preserve composition. -/
theorem homMapPullbackOver_comp {g : Y ⟶ X} {g' : Z ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) {M N K : X.Modules}
    (a : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N)
    (c : (Scheme.Modules.pullback g).obj N ⟶ (Scheme.Modules.pullback g).obj K) :
    homMapPullbackOver t (a ≫ c) = homMapPullbackOver t a ≫ homMapPullbackOver t c := by
  simp [homMapPullbackOver, homMapPullback, Category.assoc]

/-- Transported actual module maps preserve identity maps. -/
theorem homMapPullbackOver_id {g : Y ⟶ X} {g' : Z ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (M : X.Modules) :
    homMapPullbackOver t (𝟙 ((Scheme.Modules.pullback g).obj M)) =
      𝟙 ((Scheme.Modules.pullback g').obj M) := by
  simp [homMapPullbackOver, homMapPullback]

/-- The affine structure-isomorphism scheme represents actual isomorphisms naturally on all slice tests. -/
theorem structureIsoSchemePoints_natural (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (a : Over.mk g ⟶ structureIsoScheme E F hE hF) :
    structureIsoSchemePoints E F hE hF g' (t ≫ a) =
      pullStructureTestIso E F hE hF t (structureIsoSchemePoints E F hE hF g a) := by
  apply Iso.ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullStructureTestIso_onSort, structureIsoSchemePoints_onSort, structureIsoSchemePoints_onSort]
  have h := congrArg (fun p => p.1 s)
    (carrierPairSchemePoints_precomp E F hE hF t (a ≫ structureIsoInclusion E F hE hF))
  simpa only [pullCarrierPairOver, Category.assoc] using h

/-- Full-subcategory isomorphism lifting leaves every actual forward carrier map unchanged. -/
private theorem objectPropertyIsoMk_onSort (Q : ObjectProperty (SchemeTensorStructure X sig))
    {A B : Q.FullSubcategory} (e : A.obj ≅ B.obj) (s) :
    (ObjectProperty.isoMk Q e).hom.hom.onSort s = e.hom.onSort s := rfl

/-- Full-subcategory lifting also leaves every actual inverse carrier map unchanged. -/
private theorem objectPropertyIsoMk_inv_onSort (Q : ObjectProperty (SchemeTensorStructure X sig))
    {A B : Q.FullSubcategory} (e : A.obj ≅ B.obj) (s) :
    (ObjectProperty.isoMk Q e).inv.hom.onSort s = e.inv.onSort s := rfl

section Realizations

variable {k : Type u} [CommRing k] (P : AffineLawPresentation k sig)
    (rank : sig.SortType → ℕ) {b : X ⟶ Spec (CommRingCat.of k)}

/-- The actual affine fixed-base scheme of isomorphisms between the given realizations. -/
def realizationIsoScheme (E F : SchemeRealization P rank b) : Over X :=
  structureIsoScheme E.obj F.obj (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1)

/-- Realization isomorphisms are parametrized by an actual affine scheme over the fixed test base. -/
theorem realizationIsoScheme_affine (E F : SchemeRealization P rank b) :
    IsAffineHom (realizationIsoScheme P rank E F).hom :=
  structureIsoScheme_affine E.obj F.obj (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1)

/-- All test points of the fixed-base affine scheme are exactly actual realization isomorphisms. -/
def realizationIsoSchemePoints (E F : SchemeRealization P rank b) (g : Y ⟶ X) :
    (Over.mk g ⟶ realizationIsoScheme P rank E F) ≃
      ((schemeRealizationPullback P rank b g).obj E ≅ (schemeRealizationPullback P rank b g).obj F) :=
  (structureIsoSchemePoints E.obj F.obj (fun s => (E.property.1 s).1)
    (fun s => (F.property.1 s).1) g).trans
      ((schemeRealizationProperty P rank (g ≫ b)).fullyFaithfulι.isoEquiv
        (X := (schemeRealizationPullback P rank b g).obj E)
        (Y := (schemeRealizationPullback P rank b g).obj F)).symm


/-- Equality of actual classified isomorphisms detects equality of parameter-scheme morphisms. -/
theorem realizationIsoScheme_hom_ext (E F : SchemeRealization P rank b) (A : Over X)
    {a c : A ⟶ realizationIsoScheme P rank E F}
    (h : realizationIsoSchemePoints P rank E F A.hom a =
      realizationIsoSchemePoints P rank E F A.hom c) : a = c :=
  (realizationIsoSchemePoints P rank E F A.hom).injective h

/-- The realization-level classifier retains the actual forward carrier maps. -/
theorem realizationIsoSchemePoints_onSort (E F : SchemeRealization P rank b) (g : Y ⟶ X)
    (a : Over.mk g ⟶ realizationIsoScheme P rank E F) (s) :
    (realizationIsoSchemePoints P rank E F g a).hom.hom.onSort s =
      (structureIsoSchemePoints E.obj F.obj (fun s => (E.property.1 s).1)
        (fun s => (F.property.1 s).1) g a).hom.onSort s := rfl

/-- Pull back an actual realization isomorphism along an arbitrary morphism of slice tests. -/
def pullRealizationIsoOver (E F : SchemeRealization P rank b)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : (schemeRealizationPullback P rank b g).obj E ≅
      (schemeRealizationPullback P rank b g).obj F) :
    (schemeRealizationPullback P rank b g').obj E ≅
      (schemeRealizationPullback P rank b g').obj F :=
  ObjectProperty.isoMk (schemeRealizationProperty P rank (g' ≫ b))
    (X := (schemeRealizationPullback P rank b g').obj E)
    (Y := (schemeRealizationPullback P rank b g').obj F)
    (pullStructureTestIso E.obj F.obj (fun s => (E.property.1 s).1)
      (fun s => (F.property.1 s).1) t
      ((schemeRealizationProperty P rank (g ≫ b)).ι.mapIso e))

/-- Pullback of represented actual isomorphisms has the usual module pullback formula. -/
theorem pullRealizationIsoOver_onSort (E F : SchemeRealization P rank b)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : (schemeRealizationPullback P rank b g).obj E ≅
      (schemeRealizationPullback P rank b g).obj F) (s) :
    (pullRealizationIsoOver P rank E F t e).hom.hom.onSort s =
      homMapPullbackOver t (e.hom.hom.onSort s) :=
  (objectPropertyIsoMk_onSort (schemeRealizationProperty P rank (g' ≫ b))
    (A := (schemeRealizationPullback P rank b g').obj E)
    (B := (schemeRealizationPullback P rank b g').obj F)
    (pullStructureTestIso E.obj F.obj (fun s => (E.property.1 s).1)
      (fun s => (F.property.1 s).1) t
      ((schemeRealizationProperty P rank (g ≫ b)).ι.mapIso e)) s).trans
    (pullStructureTestIso_onSort E.obj F.obj (fun s => (E.property.1 s).1)
      (fun s => (F.property.1 s).1) t
      ((schemeRealizationProperty P rank (g ≫ b)).ι.mapIso e) s)


/-- Pullback retains the actual inverse carrier maps as well. -/
theorem pullRealizationIsoOver_inv_onSort (E F : SchemeRealization P rank b)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : (schemeRealizationPullback P rank b g).obj E ≅
      (schemeRealizationPullback P rank b g).obj F) (s) :
    (pullRealizationIsoOver P rank E F t e).inv.hom.onSort s =
      homMapPullbackOver t (e.inv.hom.onSort s) :=
  (objectPropertyIsoMk_inv_onSort (schemeRealizationProperty P rank (g' ≫ b))
    (A := (schemeRealizationPullback P rank b g').obj E)
    (B := (schemeRealizationPullback P rank b g').obj F)
    (pullStructureTestIso E.obj F.obj (fun s => (E.property.1 s).1)
      (fun s => (F.property.1 s).1) t
      ((schemeRealizationProperty P rank (g ≫ b)).ι.mapIso e)) s).trans
    (pullStructureTestIso_inv_onSort E.obj F.obj (fun s => (E.property.1 s).1)
      (fun s => (F.property.1 s).1) t
      ((schemeRealizationProperty P rank (g ≫ b)).ι.mapIso e) s)

/-- Pullback of actual realization isomorphisms preserves inversion. -/
theorem pullRealizationIsoOver_symm (E F : SchemeRealization P rank b)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : (schemeRealizationPullback P rank b g).obj E ≅
      (schemeRealizationPullback P rank b g).obj F) :
    pullRealizationIsoOver P rank F E t e.symm = (pullRealizationIsoOver P rank E F t e).symm := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  exact (pullRealizationIsoOver_onSort P rank F E t e.symm s).trans
    (pullRealizationIsoOver_inv_onSort P rank E F t e s).symm

/-- Pullback of actual realization isomorphisms preserves composition. -/
theorem pullRealizationIsoOver_trans (E F G : SchemeRealization P rank b)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : (schemeRealizationPullback P rank b g).obj E ≅
      (schemeRealizationPullback P rank b g).obj F)
    (c : (schemeRealizationPullback P rank b g).obj F ≅
      (schemeRealizationPullback P rank b g).obj G) :
    pullRealizationIsoOver P rank E G t (e ≪≫ c) =
      pullRealizationIsoOver P rank E F t e ≪≫ pullRealizationIsoOver P rank F G t c := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  change (pullRealizationIsoOver P rank E G t (e ≪≫ c)).hom.hom.onSort s =
    (pullRealizationIsoOver P rank E F t e).hom.hom.onSort s ≫
      (pullRealizationIsoOver P rank F G t c).hom.hom.onSort s
  rw [pullRealizationIsoOver_onSort, pullRealizationIsoOver_onSort,
    pullRealizationIsoOver_onSort]
  exact homMapPullbackOver_comp t (e.hom.hom.onSort s) (c.hom.hom.onSort s)

/-- Pullback of actual realization isomorphisms preserves the identity isomorphism. -/
theorem pullRealizationIsoOver_refl (E : SchemeRealization P rank b)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g) :
    pullRealizationIsoOver P rank E E t (Iso.refl _) = Iso.refl _ := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullRealizationIsoOver_onSort]
  exact homMapPullbackOver_id t (E.obj.carrier s)

/-- The affine isomorphism scheme represents actual realization isomorphisms naturally on the entire slice. -/
theorem realizationIsoSchemePoints_natural (E F : SchemeRealization P rank b)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (a : Over.mk g ⟶ realizationIsoScheme P rank E F) :
    realizationIsoSchemePoints P rank E F g' (t ≫ a) =
      pullRealizationIsoOver P rank E F t (realizationIsoSchemePoints P rank E F g a) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullRealizationIsoOver_onSort, realizationIsoSchemePoints_onSort,
    realizationIsoSchemePoints_onSort]
  have h := congrArg (fun e => e.hom.onSort s)
    (structureIsoSchemePoints_natural E.obj F.obj (fun s => (E.property.1 s).1)
      (fun s => (F.property.1 s).1) t a)
  dsimp only at h
  rw [pullStructureTestIso_onSort] at h
  exact h

/-- Actual isomorphism pullback along the identity slice test is strictly the identity. -/
theorem pullRealizationIsoOver_identityTest (E F : SchemeRealization P rank b)
    (g : Y ⟶ X)
    (e : (schemeRealizationPullback P rank b g).obj E ≅
      (schemeRealizationPullback P rank b g).obj F) :
    pullRealizationIsoOver P rank E F (𝟙 (Over.mk g)) e = e := by
  have h := realizationIsoSchemePoints_natural P rank E F (𝟙 (Over.mk g))
    ((realizationIsoSchemePoints P rank E F g).symm e)
  simpa only [Category.id_comp, Equiv.apply_symm_apply] using h.symm

/-- Actual isomorphism pullback composes strictly on arbitrary slice tests. -/
theorem pullRealizationIsoOver_compTest (E F : SchemeRealization P rank b)
    {W : Scheme.{u}} {g : Y ⟶ X} {g' : Z ⟶ X} {g'' : W ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (v : Over.mk g'' ⟶ Over.mk g')
    (e : (schemeRealizationPullback P rank b g).obj E ≅
      (schemeRealizationPullback P rank b g).obj F) :
    pullRealizationIsoOver P rank E F (v ≫ t) e =
      pullRealizationIsoOver P rank E F v (pullRealizationIsoOver P rank E F t e) := by
  let a := (realizationIsoSchemePoints P rank E F g).symm e
  have ht := realizationIsoSchemePoints_natural P rank E F t a
  have hv := realizationIsoSchemePoints_natural P rank E F v (t ≫ a)
  have hvt := realizationIsoSchemePoints_natural P rank E F (v ≫ t) a
  simp only [a, Equiv.apply_symm_apply] at ht hvt
  rw [Category.assoc] at hvt
  exact hvt.symm.trans (hv.trans (congrArg (pullRealizationIsoOver P rank E F v) ht))

/-- The inverse classifier commutes with pullback on every actual slice test. -/
theorem realizationIsoSchemePoints_symm_natural (E F : SchemeRealization P rank b)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (e : (schemeRealizationPullback P rank b g).obj E ≅
      (schemeRealizationPullback P rank b g).obj F) :
    (realizationIsoSchemePoints P rank E F g').symm (pullRealizationIsoOver P rank E F t e) =
      t ≫ (realizationIsoSchemePoints P rank E F g).symm e := by
  apply (realizationIsoSchemePoints P rank E F g').injective
  rw [Equiv.apply_symm_apply, realizationIsoSchemePoints_natural, Equiv.apply_symm_apply]

/-- An actual map to a parameter scheme gives the corresponding morphism of slice tests. -/
def testMorphismOfPoint (A : Over X) {g : Y ⟶ X} (a : Over.mk g ⟶ A) :
    Over.mk g ⟶ Over.mk A.hom := Over.homMk a.left a.w

/-- Naturality also applies directly to a point of an arbitrary parameter scheme. -/
theorem realizationIsoSchemePoints_precomp (E F : SchemeRealization P rank b)
    (A : Over X) {g : Y ⟶ X} (a : Over.mk g ⟶ A)
    (h : A ⟶ realizationIsoScheme P rank E F) :
    realizationIsoSchemePoints P rank E F g (a ≫ h) =
      pullRealizationIsoOver P rank E F (testMorphismOfPoint A a)
        (realizationIsoSchemePoints P rank E F A.hom h) :=
  realizationIsoSchemePoints_natural P rank E F (testMorphismOfPoint A a) h

/-- The actual universal isomorphism over the affine isomorphism scheme. -/
def realizationIsoSchemeUniversal (E F : SchemeRealization P rank b) :
    (schemeRealizationPullback P rank b (realizationIsoScheme P rank E F).hom).obj E ≅
      (schemeRealizationPullback P rank b (realizationIsoScheme P rank E F).hom).obj F :=
  realizationIsoSchemePoints P rank E F (realizationIsoScheme P rank E F).hom
    (Over.homMk (𝟙 _) (Category.id_comp _))

/-- Every represented isomorphism is the actual pullback of the universal isomorphism. -/
theorem realizationIsoSchemePoints_universal (E F : SchemeRealization P rank b)
    (g : Y ⟶ X) (a : Over.mk g ⟶ realizationIsoScheme P rank E F) :
    realizationIsoSchemePoints P rank E F g a =
      pullRealizationIsoOver P rank E F (Over.homMk a.left a.w)
        (realizationIsoSchemeUniversal P rank E F) := by
  have h := realizationIsoSchemePoints_natural P rank E F
    (Over.homMk a.left a.w : Over.mk g ⟶ Over.mk (realizationIsoScheme P rank E F).hom)
    (Over.homMk (𝟙 _) (Category.id_comp _))
  have ha : (Over.homMk a.left a.w : Over.mk g ⟶ Over.mk (realizationIsoScheme P rank E F).hom) ≫
      (Over.homMk (𝟙 _) (Category.id_comp _) : Over.mk (realizationIsoScheme P rank E F).hom ⟶
        realizationIsoScheme P rank E F) = a := by
    apply Over.OverMorphism.ext
    exact Category.comp_id _
  rw [ha] at h
  exact h


/-- The identity isomorphism defines an actual section of the affine isomorphism scheme. -/
def realizationIsoSchemeIdentity (E : SchemeRealization P rank b) :
    Over.mk (𝟙 X) ⟶ realizationIsoScheme P rank E E :=
  (realizationIsoSchemePoints P rank E E (𝟙 X)).symm (Iso.refl _)

/-- On every test scheme, the identity section gives the actual identity isomorphism. -/
theorem realizationIsoSchemePoints_identity (E : SchemeRealization P rank b)
    (g : Y ⟶ X) :
    realizationIsoSchemePoints P rank E E g
      ((Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 X)) ≫
        realizationIsoSchemeIdentity P rank E) = Iso.refl _ := by
  rw [realizationIsoSchemePoints_natural, realizationIsoSchemeIdentity,
    Equiv.apply_symm_apply, pullRealizationIsoOver_refl]

/-- Inversion is an actual morphism between the affine isomorphism schemes. -/
def realizationIsoSchemeInverse (E F : SchemeRealization P rank b) :
    realizationIsoScheme P rank E F ⟶ realizationIsoScheme P rank F E :=
  (realizationIsoSchemePoints P rank F E (realizationIsoScheme P rank E F).hom).symm
    (realizationIsoSchemeUniversal P rank E F).symm

/-- On every test scheme, the inversion morphism inverts the actual realization isomorphism. -/
theorem realizationIsoSchemePoints_inverse (E F : SchemeRealization P rank b)
    (g : Y ⟶ X) (a : Over.mk g ⟶ realizationIsoScheme P rank E F) :
    realizationIsoSchemePoints P rank F E g (a ≫ realizationIsoSchemeInverse P rank E F) =
      (realizationIsoSchemePoints P rank E F g a).symm := by
  have h := realizationIsoSchemePoints_natural P rank F E
    (Over.homMk a.left a.w : Over.mk g ⟶ Over.mk (realizationIsoScheme P rank E F).hom)
    (realizationIsoSchemeInverse P rank E F)
  change realizationIsoSchemePoints P rank F E g (a ≫ realizationIsoSchemeInverse P rank E F) = _ at h
  rw [realizationIsoSchemeInverse, Equiv.apply_symm_apply, pullRealizationIsoOver_symm] at h
  exact h.trans (congrArg Iso.symm (realizationIsoSchemePoints_universal P rank E F g a)).symm


end Realizations

end

end SHIGURE.RealizationFamilies.Quotient
