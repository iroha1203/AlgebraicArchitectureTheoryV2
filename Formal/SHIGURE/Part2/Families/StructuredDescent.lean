import Formal.SHIGURE.Part2.Families.SchemeRealizations
import Formal.SHIGURE.Part2.Families.FppfLawReflection
import Formal.SHIGURE.Part2.Families.StructuredOperationDescent
import Formal.SHIGURE.Part2.Families.PolynomialSignatureRename
import Formal.SHIGURE.Part2.Families.SignatureRename
import Formal.SHIGURE.Part2.Families.SignatureRenameEvaluation
import Formal.SHIGURE.Part2.Schemes.StrongTransDescent
import Formal.SHIGURE.Part2.Schemes.FiniteLocallyFreeDescent
import Formal.SHIGURE.Part2.Schemes.FppfBaseMaps
import Formal.SHIGURE.Part2.Schemes.FppfDescentData
import Formal.SHIGURE.Part2.Schemes.Effective.FppfStack
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Effective descent of actual realization structures

Lemma 6.2: realization objects and all structure-preserving sheaf maps
have effective Zariski and fppf descent, and their maximal subgroupoids
form an fppf stack. The same module pullback occurs in declaration
restriction and coefficient restriction.

## Implementation notes

Descent data and comparisons are mathlib's constructions for the actual
all-schemes pseudofunctor. They retain primitive sheaf maps and base maps;
a separate tuple of affine coefficient structures would not be the same
descent category. The declaration API uses syntactic renaming of the
written Laws. It does not take Law-preservation as a certificate field.
Carrier maps and primitive operations descend through the quasi-coherent
module comparison. The prescribed ranks and written Laws are reflected
by the original covering family.
-/

namespace SHIGURE.RealizationFamilies

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor Opposite SchemeDescent

noncomputable section

universe u v

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- The structured pseudofunctor forgets to the existing quasi-coherent
module pseudofunctor at each sort. Implementation notes: fiber maps and
their naturality are the actual carrier functor and sheaf pullback; this
connection lets structured descent reuse the existing module descent. -/
def schemeCarrierStrongTrans (s : sig.SortType) :
    StrongTrans (schemeRealizationsPseudofunctor P rank)
      quasiCoherentModulesPseudofunctor where
  app X := (allSchemeCarrierFunctor P rank X.as.unop s).toCatHom
  naturality f := Cat.Hom.isoMk (allSchemeCarrierPullbackIso P rank f.as.unop s)
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have eq : η = 𝟙 _ := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply ObjectProperty.hom_ext
    change (𝟙 _ ≫ (Scheme.Modules.pullbackId X.as.unop).hom.app (A.obj.2.carrier s)) =
      (Scheme.Modules.pullbackId X.as.unop).hom.app (A.obj.2.carrier s) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply ObjectProperty.hom_ext
    change (𝟙 _ ≫ (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app
      (A.obj.2.carrier s)) =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app (A.obj.2.carrier s) ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (Scheme.Modules.pullback g.as.unop).map (𝟙 _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rw [(Scheme.Modules.pullback g.as.unop).map_id]
    rfl

/-- The maximal realization subgroupoid also forgets to the actual
quasi-coherent carrier. Implementation notes: the fiber map is Core's
inclusion followed by the existing carrier functor, retaining the actual
module isomorphism on each carrier. -/
def schemeCoreCarrierStrongTrans (s : sig.SortType) :
    StrongTrans (schemeRealizationCorePseudofunctor P rank)
      quasiCoherentModulesPseudofunctor where
  app X := (Core.inclusion _ ⋙ allSchemeCarrierFunctor P rank X.as.unop s).toCatHom
  naturality f := Cat.Hom.isoMk (NatIso.ofComponents (fun A =>
    ObjectProperty.isoMk _ (Iso.refl _)) (by
      intro A B m
      apply ObjectProperty.hom_ext
      change (Scheme.Modules.pullback f.as.unop).map (m.iso.hom.hom.2.onSort s) ≫ 𝟙 _ =
        𝟙 _ ≫ (Scheme.Modules.pullback f.as.unop).map (m.iso.hom.hom.2.onSort s)
      simp only [Category.id_comp, Category.comp_id]))
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have eq : η = 𝟙 _ := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply ObjectProperty.hom_ext
    change (𝟙 _ ≫ (Scheme.Modules.pullbackId X.as.unop).hom.app (A.of.obj.2.carrier s)) =
      (Scheme.Modules.pullbackId X.as.unop).hom.app (A.of.obj.2.carrier s) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply ObjectProperty.hom_ext
    change (𝟙 _ ≫ (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app
      (A.of.obj.2.carrier s)) =
      (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv.app (A.of.obj.2.carrier s) ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (Scheme.Modules.pullback g.as.unop).map (𝟙 _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rw [(Scheme.Modules.pullback g.as.unop).map_id]
    rfl

/-- The actual realization descent category of Lemma 6.2 over an fppf
family, with all structure-preserving maps between descent data. -/
abbrev FppfRealizationDescentData {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :=
  (schemeRealizationsPseudofunctor P rank).DescentData cover.f


open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

/-- Carrier projection of the structured pseudofunctor composition constraint. -/
private theorem realization_mapComp'_hom_carrier
    {A B C : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (eq : f ≫ g = fg)
    (M : (schemeRealizationsPseudofunctor P rank).obj A) (s : sig.SortType) :
    (((schemeRealizationsPseudofunctor P rank).mapComp' f g fg eq).hom.toNatTrans.app M).hom.2.onSort s =
      ((quasiCoherentModulesPseudofunctor.mapComp' f g fg eq).hom.toNatTrans.app
        ((allSchemeCarrierFunctor P rank A.as.unop s).obj M)).hom := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  cases f
  cases g
  rfl

/-- Carrier projection of the inverse structured composition constraint. -/
private theorem realization_mapComp'_inv_carrier
    {A B C : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (eq : f ≫ g = fg)
    (M : (schemeRealizationsPseudofunctor P rank).obj A) (s : sig.SortType) :
    (((schemeRealizationsPseudofunctor P rank).mapComp' f g fg eq).inv.toNatTrans.app M).hom.2.onSort s =
      ((quasiCoherentModulesPseudofunctor.mapComp' f g fg eq).inv.toNatTrans.app
        ((allSchemeCarrierFunctor P rank A.as.unop s).obj M)).hom := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  cases f
  cases g
  rfl

/-- Carrier projection commutes with the actual overlap pullback of a map. -/
private theorem realization_pullHom_carrier
    {X₁ X₂ Y Y' : Scheme.{u}}
    {M : allSchemeRealizations P rank X₁} {N : allSchemeRealizations P rank X₂}
    {p : Y ⟶ X₁} {q : Y ⟶ X₂}
    (m : (allSchemeRealizationPullback P rank p).obj M ⟶
      (allSchemeRealizationPullback P rank q).obj N)
    (g : Y' ⟶ Y) (gp : Y' ⟶ X₁) (gq : Y' ⟶ X₂)
    (hp : g ≫ p = gp) (hq : g ≫ q = gq) (s : sig.SortType) :
    (pullHom (F := schemeRealizationsPseudofunctor P rank) m g gp gq hp hq).hom.2.onSort s =
      (pullHom (F := quasiCoherentModulesPseudofunctor)
        (M₁ := (allSchemeCarrierFunctor P rank X₁ s).obj M)
        (M₂ := (allSchemeCarrierFunctor P rank X₂ s).obj N)
        (f₁ := p) (f₂ := q) (ObjectProperty.homMk (m.hom.2.onSort s)) g gp gq hp hq).hom := by
  change
    (((schemeRealizationsPseudofunctor P rank).mapComp' p.op.toLoc g.op.toLoc gp.op.toLoc _).hom.toNatTrans.app M).hom.2.onSort s ≫
      (Scheme.Modules.pullback g).map (m.hom.2.onSort s) ≫
      (((schemeRealizationsPseudofunctor P rank).mapComp' q.op.toLoc g.op.toLoc gq.op.toLoc _).inv.toNatTrans.app N).hom.2.onSort s = _
  rw [realization_mapComp'_hom_carrier, realization_mapComp'_inv_carrier]
  rfl

/-- The actual carrier at one sort of structured descent data, including
all transition maps on the original overlap test objects. -/
def realizationCarrierDescentData {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) :
    FppfModuleDescentData cover where
  obj i := (allSchemeCarrierFunctor P rank (cover.X i) s).obj (D.obj i)
  hom _ q _ _ p r hp hr := ObjectProperty.homMk ((D.hom q p r hp hr).hom.2.onSort s)
  pullHom_hom _ _ g q q' eq _ _ p r hp hr gp gr hgp hgr := by
    apply ObjectProperty.hom_ext
    rw [← realization_pullHom_carrier P rank _ g gp gr hgp hgr s]
    exact congrArg (fun m => m.hom.2.onSort s) (D.pullHom_hom g q q' eq p r hp hr gp gr hgp hgr)
  hom_self _ q _ p hp := ObjectProperty.hom_ext _
    (congrArg (fun m => m.hom.2.onSort s) (D.hom_self q p hp))
  hom_comp _ q _ _ _ p r t hp hr ht := ObjectProperty.hom_ext _
    (congrArg (fun m => m.hom.2.onSort s) (D.hom_comp q p r t hp hr ht))

/-- Carrier families for the operation descent theorem, indexed by the original cover. -/
private def realizationLocalCarriers {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (i : cover.I₀) :
    sig.SortType → (cover.X i).Modules :=
  (D.obj i).obj.2.carrier

/-- Read an overlap carrier map through the thin quasi-coherent datum,
so applying the operation descent API retains no primitive-structure parameters. -/
private def realizationTransitionCarrier {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) :
    ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (_hp : p ≫ cover.f i = q) (_hr : r ≫ cover.f j = q) (s : sig.SortType),
      (Scheme.Modules.pullback p).obj (realizationLocalCarriers P rank cover D i s) ⟶
        (Scheme.Modules.pullback r).obj (realizationLocalCarriers P rank cover D j s) :=
  fun {_Y} q {_i _j} p r hp hr s =>
    ((realizationCarrierDescentData P rank cover D s).hom q p r hp hr).hom

/-- Restrict global actual sheaf realizations to their fppf descent data. -/
abbrev fppfRealizationComparison {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :=
  (schemeRealizationsPseudofunctor P rank).toDescentData cover.f


/-- The canonical structured transition has the canonical module transition on each carrier. -/
private theorem realization_canonical_hom_carrier
    {X Y : Scheme.{u}} {I : Type v} {U : I → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    (A : allSchemeRealizations P rank X) (q : Y ⟶ X) {i j : I}
    (p : Y ⟶ U i) (r : Y ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q)
    (s : sig.SortType) :
    ((((schemeRealizationsPseudofunctor P rank).toDescentData f).obj A).hom q p r hp hr).hom.2.onSort s =
      (((quasiCoherentModulesPseudofunctor.toDescentData f).obj
        ((allSchemeCarrierFunctor P rank X s).obj A)).hom q p r hp hr).hom := by
  change
    (((schemeRealizationsPseudofunctor P rank).mapComp' (f i).op.toLoc p.op.toLoc q.op.toLoc _).inv.toNatTrans.app A).hom.2.onSort s ≫
      (((schemeRealizationsPseudofunctor P rank).mapComp' (f j).op.toLoc r.op.toLoc q.op.toLoc _).hom.toNatTrans.app A).hom.2.onSort s = _
  rw [realization_mapComp'_inv_carrier, realization_mapComp'_hom_carrier]
  rfl

/-- The underlying module map of quasi-coherent pullback is the actual sheaf pullback map. -/
private theorem quasiCoherent_pullback_map_hom {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : quasiCoherentModulesPseudofunctor.obj (.mk (op X))} (m : M ⟶ N) :
    ((quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor.map m).hom =
      (Scheme.Modules.pullback f).map m.hom := by
  rfl

/-- Apply the carrier strong transformation to a map between canonical structured descent data. -/
private def realization_canonical_carrier_map
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : allSchemeRealizations P rank X}
    (m : (fppfRealizationComparison P rank cover).obj A ⟶
      (fppfRealizationComparison P rank cover).obj B) (s : sig.SortType) :
    (fppfModuleComparison cover).obj ((allSchemeCarrierFunctor P rank X s).obj A) ⟶
      (fppfModuleComparison cover).obj ((allSchemeCarrierFunctor P rank X s).obj B) :=
  ((strongTransToDescentDataIso (schemeCarrierStrongTrans P rank s) cover.f).app A).inv ≫
    (strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).map m ≫
      ((strongTransToDescentDataIso (schemeCarrierStrongTrans P rank s) cover.f).app B).hom

/-- The carrier descent map retains every original local sheaf map. -/
private theorem realization_canonical_carrier_map_hom {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {A B : allSchemeRealizations P rank X}
    (m : (fppfRealizationComparison P rank cover).obj A ⟶
      (fppfRealizationComparison P rank cover).obj B) (s : sig.SortType) (i : cover.I₀) :
    ((realization_canonical_carrier_map P rank cover m s).hom i).hom =
      (m.hom i).hom.2.onSort s := by
  simp only [realization_canonical_carrier_map, DescentData.comp_hom,
    strongTransDescentFunctor_map_hom]
  change (𝟙 _ ≫ (m.hom i).hom.2.onSort s ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

/-- Fppf pullbacks detect equality of actual quasi-coherent module maps.
This is the separatedness part of the already proved module comparison. -/
theorem quasiCoherentMap_eq_of_fppf {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {M N : X.Modules} (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    {a b : M ⟶ N} (eq : ∀ i,
      (Scheme.Modules.pullback (cover.f i)).map a = (Scheme.Modules.pullback (cover.f i)).map b) :
    a = b := by
  letI := fppfModuleComparison_isEquivalence cover
  have equal : (fppfModuleComparison cover).map
      (ObjectProperty.homMk a : (⟨M, hM⟩ : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) ⟶ ⟨N, hN⟩) =
    (fppfModuleComparison cover).map (ObjectProperty.homMk b) := by
    apply DescentData.hom_ext
    intro i
    exact ObjectProperty.hom_ext _ (eq i)
  exact congrArg (fun m => m.hom) ((fppfModuleComparison cover).map_injective equal)


/-- Recover a global carrier map through the existing module comparison. -/
private def realization_descended_carrier_map
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : allSchemeRealizations P rank X}
    (m : (fppfRealizationComparison P rank cover).obj A ⟶
      (fppfRealizationComparison P rank cover).obj B) (s : sig.SortType) :
    A.obj.2.carrier s ⟶ B.obj.2.carrier s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact ((fppfModuleComparison cover).preimage
    (realization_canonical_carrier_map P rank cover m s)).hom

/-- The recovered carrier map restricts to each original local map. -/
private theorem realization_descended_carrier_map_eq
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : allSchemeRealizations P rank X}
    (m : (fppfRealizationComparison P rank cover).obj A ⟶
      (fppfRealizationComparison P rank cover).obj B) (s : sig.SortType) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).map (realization_descended_carrier_map P rank cover m s) =
      (m.hom i).hom.2.onSort s := by
  letI := fppfModuleComparison_isEquivalence cover
  have eq := congrArg (fun m => (m.hom i).hom)
    ((fppfModuleComparison cover).map_preimage (realization_canonical_carrier_map P rank cover m s))
  change ((quasiCoherentModulesPseudofunctor.map (cover.f i).op.toLoc).toFunctor.map
    ((fppfModuleComparison cover).preimage (realization_canonical_carrier_map P rank cover m s))).hom =
      ((realization_canonical_carrier_map P rank cover m s).hom i).hom at eq
  rw [quasiCoherent_pullback_map_hom, realization_canonical_carrier_map_hom] at eq
  exact eq

/-- Operation preservation is reflected by fppf pullback on actual
quasi-coherent carriers. This is the map part of Lemma 6.2. -/
theorem operation_preservation_of_fppf {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {S : Type u} {E F : S → X.Modules}
    (hE : ∀ s, IsQuasiCoherentModule (E s)) (hF : ∀ s, IsQuasiCoherentModule (F s))
    (m : ∀ s, E s ⟶ F s) (ss : List S) (out : S)
    (a : tensorModules E ss ⟶ E out) (b : tensorModules F ss ⟶ F out)
    (locally : ∀ i,
      ((tensorModulesPullbackIso (cover.f i) E hE ss).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map a) ≫
          (Scheme.Modules.pullback (cover.f i)).map (m out) =
      tensorModulesMap (fun s => (Scheme.Modules.pullback (cover.f i)).map (m s)) ss ≫
        ((tensorModulesPullbackIso (cover.f i) F hF ss).inv ≫
          (Scheme.Modules.pullback (cover.f i)).map b)) :
    a ≫ m out = tensorModulesMap m ss ≫ b := by
  apply quasiCoherentMap_eq_of_fppf cover (tensorModules_isQuasiCoherent E hE ss) (hF out)
  intro i
  rw [(Scheme.Modules.pullback (cover.f i)).map_comp,
    (Scheme.Modules.pullback (cover.f i)).map_comp]
  apply (cancel_epi (tensorModulesPullbackIso (cover.f i) E hE ss).inv).1
  have natural := tensorModulesPullbackIso_naturality (cover.f i) hE hF m ss
  have invnatural : (tensorModulesPullbackIso (cover.f i) E hE ss).inv ≫
      (Scheme.Modules.pullback (cover.f i)).map (tensorModulesMap m ss) =
    tensorModulesMap (fun s => (Scheme.Modules.pullback (cover.f i)).map (m s)) ss ≫
      (tensorModulesPullbackIso (cover.f i) F hF ss).inv := by
    apply (cancel_mono (tensorModulesPullbackIso (cover.f i) F hF ss).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [natural, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, locally i]
  simpa only [Category.assoc] using
    congrArg (fun t => t ≫ (Scheme.Modules.pullback (cover.f i)).map b) invnatural.symm

/-- Primitive operation preservation of the recovered carrier maps is reflected by the fppf cover. -/
private def realization_descended_structure_map
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : allSchemeRealizations P rank X}
    (m : (fppfRealizationComparison P rank cover).obj A ⟶
      (fppfRealizationComparison P rank cover).obj B) : A.obj.2 ⟶ B.obj.2 where
  onSort := realization_descended_carrier_map P rank cover m
  preservesTotal op := by
    apply operation_preservation_of_fppf cover
      ((allSchemeToQuasiCoherent P rank X).obj A).property
      ((allSchemeToQuasiCoherent P rank X).obj B).property
    intro i
    simp only [realization_descended_carrier_map_eq]
    exact (m.hom i).hom.2.preservesTotal op
  preservesQuantity q := by
    apply operation_preservation_of_fppf cover
      ((allSchemeToQuasiCoherent P rank X).obj A).property
      ((allSchemeToQuasiCoherent P rank X).obj B).property
    intro i
    simp only [realization_descended_carrier_map_eq]
    exact (m.hom i).hom.2.preservesQuantity q

/-- Combine the descended primitive map with equality of the actual coefficient maps. -/
private def realization_descended_all_map
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : allSchemeRealizations P rank X}
    (m : (fppfRealizationComparison P rank cover).obj A ⟶
      (fppfRealizationComparison P rank cover).obj B) : A ⟶ B :=
  ObjectProperty.homMk
    (Discrete.eqToHom (fppfCover_hom_ext cover (fun i => Discrete.eq_of_hom (m.hom i).hom.1)),
      realization_descended_structure_map P rank cover m)

/-- The reconstructed global map recovers the original compatible local family. -/
private theorem realization_descended_all_map_map {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {A B : allSchemeRealizations P rank X}
    (m : (fppfRealizationComparison P rank cover).obj A ⟶
      (fppfRealizationComparison P rank cover).obj B) :
    (fppfRealizationComparison P rank cover).map (realization_descended_all_map P rank cover m) = m := by
  apply DescentData.hom_ext
  intro i
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    exact realization_descended_carrier_map_eq P rank cover m s i

/-- Reconstructing the restrictions of a global map returns that map. -/
private theorem realization_descended_all_map_preimage {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {A B : allSchemeRealizations P rank X} (m : A ⟶ B) :
    realization_descended_all_map P rank cover ((fppfRealizationComparison P rank cover).map m) = m := by
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    apply quasiCoherentMap_eq_of_fppf cover
      ((A.property.1 s).1.quasiCoherent) ((B.property.1 s).1.quasiCoherent)
    intro i
    exact realization_descended_carrier_map_eq P rank cover _ s i

/-- The explicitly reconstructed structure maps prove fullness of the comparison. -/
private theorem realizationComparison_full {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P rank cover).Full where
  map_surjective m := ⟨realization_descended_all_map P rank cover m,
    realization_descended_all_map_map P rank cover m⟩

/-- Uniqueness of reconstructed carrier maps proves faithfulness of the comparison. -/
private theorem realizationComparison_faithful {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P rank cover).Faithful where
  map_injective {A B} {m n} h := by
    have eq := congrArg (realization_descended_all_map P rank cover) h
    exact (realization_descended_all_map_preimage P rank cover m).symm.trans
      (eq.trans (realization_descended_all_map_preimage P rank cover n))

/-- The actual structured comparison is fully faithful: each carrier map
descends through the module comparison and preservation is fppf local. -/
def fppfRealizationComparison_fullyFaithful {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P rank cover).FullyFaithful := by
  letI := realizationComparison_full P rank cover
  letI := realizationComparison_faithful P rank cover
  exact Functor.FullyFaithful.ofFullyFaithful (fppfRealizationComparison P rank cover)

/-- Choose the quasi-coherent module supplied by effective module descent. -/
private def realizationInverseCarrier {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objPreimage (realizationCarrierDescentData P rank cover D s)

/-- Retain the actual module underlying the chosen global carrier. -/
private def realizationDescendedRawCarrier {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) : X.Modules :=
  (realizationInverseCarrier P rank cover D s).obj

/-- The chosen descended carrier is quasi-coherent. -/
private theorem realizationDescendedRawCarrier_quasiCoherent {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) :
    IsQuasiCoherentModule (realizationDescendedRawCarrier P rank cover D s) :=
  (realizationInverseCarrier P rank cover D s).property

/-- The global carrier is displayed as its actual module and QC proof.
Implementation notes: this literal display keeps the canonical transition
formulas from expanding the chosen descent object during type checking. -/
abbrev realizationDescendedCarrier {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) :=
  ⟨realizationDescendedRawCarrier P rank cover D s,
    realizationDescendedRawCarrier_quasiCoherent P rank cover D s⟩

/-- The literal module presentation identifies with the chosen QC object. -/
private def realizationDescendedCarrierToInverseIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) :
    (⟨realizationDescendedRawCarrier P rank cover D s,
      realizationDescendedRawCarrier_quasiCoherent P rank cover D s⟩ :
        quasiCoherentModulesPseudofunctor.obj (.mk (op X))) ≅
      realizationInverseCarrier P rank cover D s :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- Effective module descent identifies the chosen global carrier with its datum. -/
private def realizationInverseCarrierComparisonIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) :
    (fppfModuleComparison cover).obj (realizationInverseCarrier P rank cover D s) ≅
      realizationCarrierDescentData P rank cover D s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objObjPreimageIso (realizationCarrierDescentData P rank cover D s)

/-- The actual comparison counit has a literal QC object as its source.
The intervening comparison is the identity on the underlying module. -/
def realizationDescendedCarrierComparisonIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) :
    (fppfModuleComparison cover).obj
      ⟨realizationDescendedRawCarrier P rank cover D s,
        realizationDescendedRawCarrier_quasiCoherent P rank cover D s⟩ ≅
      realizationCarrierDescentData P rank cover D s :=
  (fppfModuleComparison cover).mapIso (realizationDescendedCarrierToInverseIso P rank cover D s) ≪≫
    realizationInverseCarrierComparisonIso P rank cover D s

/-- The restriction of the descended carrier identifies with the original
local carrier, through the canonical comparison counit. -/
def realizationDescendedCarrierIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (i : cover.I₀) (s : sig.SortType) :
    (Scheme.Modules.pullback (cover.f i)).obj (realizationDescendedRawCarrier P rank cover D s) ≅
      (D.obj i).obj.2.carrier s := by
  exact (ObjectProperty.ι _).mapIso ((fppfModuleDescentEvaluation cover i).mapIso
    (realizationDescendedCarrierComparisonIso P rank cover D s))

/-- Project the compatibility equation of an arbitrary quasi-coherent descent map to module sheaves. -/
private theorem moduleDescentMap_raw_comm {X Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {D E : FppfModuleDescentData cover} (m : D ⟶ E)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map (m.hom i).hom ≫ (E.hom q p r hp hr).hom =
      (D.hom q p r hp hr).hom ≫ (Scheme.Modules.pullback r).map (m.hom j).hom := by
  have eq := congrArg (fun m => m.hom) (m.comm q p r hp hr)
  dsimp only [] at eq
  rw [@ObjectProperty.FullSubcategory.comp_hom Y.Modules _ (fun M => IsQuasiCoherentModule M),
    @ObjectProperty.FullSubcategory.comp_hom Y.Modules _ (fun M => IsQuasiCoherentModule M),
    quasiCoherent_pullback_map_hom p, quasiCoherent_pullback_map_hom r] at eq
  exact eq

/-- Expose the module component of the canonical QC comparison transition. -/
private theorem canonicalModuleTransition_asComparison {X Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (M : X.Modules) (hM : IsQuasiCoherentModule M)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    canonicalModuleTransition cover M hM q p r hp hr =
      (((fppfModuleComparison cover).obj ⟨M, hM⟩).hom q p r hp hr).hom := by
  dsimp only [canonicalModuleTransition]

/-- The counit carrier identifications respect every overlap transition
of the original structured descent datum. -/
theorem realizationDescendedCarrierIso_comm {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j) (hp : p ≫ cover.f i = q)
    (hr : r ≫ cover.f j = q) (s : sig.SortType) :
    (Scheme.Modules.pullback p).map (realizationDescendedCarrierIso P rank cover D i s).hom ≫
      realizationTransitionCarrier P rank cover D q p r hp hr s =
    canonicalModuleTransition cover (realizationDescendedRawCarrier P rank cover D s)
        (realizationDescendedRawCarrier_quasiCoherent P rank cover D s) q p r hp hr ≫
      (Scheme.Modules.pullback r).map (realizationDescendedCarrierIso P rank cover D j s).hom := by
  have h := moduleDescentMap_raw_comm cover
    (realizationDescendedCarrierComparisonIso P rank cover D s).hom q p r hp hr
  exact h.trans (congrArg (fun t => t ≫ (Scheme.Modules.pullback r).map
    (realizationDescendedCarrierIso P rank cover D j s).hom)
    (canonicalModuleTransition_asComparison cover (realizationDescendedRawCarrier P rank cover D s)
      (realizationDescendedRawCarrier_quasiCoherent P rank cover D s) q p r hp hr).symm)

/-- Carrier isomorphisms preserving the primitive operations determine
an actual isomorphism of primitive sheaf structures. -/
def schemeStructureIsoOfCarriers {X : Scheme.{u}} {A B : SchemeTensorStructure X sig}
    (e : ∀ s, A.carrier s ≅ B.carrier s)
    (total : ∀ op, A.total op ≫ (e _).hom =
      tensorModulesMap (fun s => (e s).hom) _ ≫ B.total op)
    (quantity : ∀ q, A.quantity q ≫ (e _).hom =
      tensorModulesMap (fun s => (e s).hom) _ ≫ B.quantity q) : A ≅ B where
  hom := { onSort := fun s => (e s).hom, preservesTotal := total, preservesQuantity := quantity }
  inv :=
    { onSort := fun s => (e s).inv
      preservesTotal := fun op => inverse_preserves_operation e _ _ _ _ (total op)
      preservesQuantity := fun q => inverse_preserves_operation e _ _ _ _ (quantity q) }
  hom_inv_id := SchemeTensorStructure.Hom.ext fun s => (e s).hom_inv_id
  inv_hom_id := SchemeTensorStructure.Hom.ext fun s => (e s).inv_hom_id

/-- Each structured transition also identifies the two pulled-back coefficient maps. -/
private theorem realization_local_base_maps_compatible {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) :
    Presieve.Arrows.Compatible (yoneda.obj (Spec (CommRingCat.of k))) cover.f
      (fun i => (D.obj i).obj.1.as) := by
  intro i j Y p r w
  exact Discrete.eq_of_hom (D.hom (p ≫ cover.f i) p r rfl w.symm).hom.1

/-- The map of the descended realization to the coefficient scheme is
descended from the original local base maps, rather than selected anew. -/
def realizationDescendedBaseMap {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) : X ⟶ Spec (CommRingCat.of k) :=
  (fppfBaseMaps_existUnique cover (fun i => (D.obj i).obj.1.as)
    (realization_local_base_maps_compatible P rank cover D)).choose

/-- The descended coefficient map recovers every original local map. -/
theorem realizationDescendedBaseMap_recovers {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (i : cover.I₀) :
    cover.f i ≫ realizationDescendedBaseMap P rank cover D = (D.obj i).obj.1.as :=
  (fppfBaseMaps_existUnique cover (fun i => (D.obj i).obj.1.as)
    (realization_local_base_maps_compatible P rank cover D)).choose_spec.1 i


/-- Finite local freeness supplies the local carrier quasi-coherence. -/
private theorem realizationLocalCarrier_quasiCoherent {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover)
    (i : cover.I₀) : ∀ s, IsQuasiCoherentModule (realizationLocalCarriers P rank cover D i s) :=
  fun s => ((D.obj i).property.1 s).1.quasiCoherent

/-- Operation gluing applies to each original local primitive map of a structured datum. -/
private theorem realization_operation_exists {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover)
    (ss : List sig.SortType) (out : sig.SortType)
    (a : ∀ i, tensorModules (realizationLocalCarriers P rank cover D i) ss ⟶ realizationLocalCarriers P rank cover D i out)
    (preserves : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (tensorModulesPullbackIso p (realizationLocalCarriers P rank cover D i)
        (realizationLocalCarrier_quasiCoherent P rank cover D i) ss).inv ≫
        (Scheme.Modules.pullback p).map (a i) ≫ realizationTransitionCarrier P rank cover D q p r hp hr out =
      tensorModulesMap (realizationTransitionCarrier P rank cover D q p r hp hr) ss ≫
        (tensorModulesPullbackIso r (realizationLocalCarriers P rank cover D j)
          (realizationLocalCarrier_quasiCoherent P rank cover D j) ss).inv ≫
          (Scheme.Modules.pullback r).map (a j)) :
    ∃ op : tensorModules (realizationDescendedRawCarrier P rank cover D) ss ⟶
      realizationDescendedRawCarrier P rank cover D out,
      ∀ i,
      ((tensorModulesPullbackIso (cover.f i)
          (realizationDescendedRawCarrier P rank cover D)
          (realizationDescendedRawCarrier_quasiCoherent P rank cover D) ss).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map op) ≫
          (realizationDescendedCarrierIso P rank cover D i out).hom =
        tensorModulesMap (fun s => (realizationDescendedCarrierIso P rank cover D i s).hom) ss ≫ a i :=
  exists_operation_of_fppf_carrier_isomorphisms cover
    (realizationDescendedRawCarrier P rank cover D)
    (realizationDescendedRawCarrier_quasiCoherent P rank cover D)
    (realizationLocalCarriers P rank cover D)
    (realizationLocalCarrier_quasiCoherent P rank cover D)
    (realizationDescendedCarrierIso P rank cover D) ss out a
    (realizationTransitionCarrier P rank cover D)
    (fun {_Y} q {_i _j} p r hp hr s =>
      realizationDescendedCarrierIso_comm P rank cover D q p r hp hr s)
    preserves

/-- Apply the operation descent API to a selected total-operation symbol. -/
private theorem realization_total_operation_exists {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) (op : sig.Total) :
    ∃ a : tensorModules (fun s => (realizationDescendedRawCarrier P rank cover D s))
        (sig.totalArity op).inputs ⟶ (realizationDescendedRawCarrier P rank cover D (sig.totalArity op).output),
      ∀ i,
        ((tensorModulesPullbackIso (cover.f i)
            (fun s => (realizationDescendedRawCarrier P rank cover D s))
            (fun s => (realizationDescendedRawCarrier_quasiCoherent P rank cover D s)) (sig.totalArity op).inputs).inv ≫
          (Scheme.Modules.pullback (cover.f i)).map a) ≫
            (realizationDescendedCarrierIso P rank cover D i (sig.totalArity op).output).hom =
          tensorModulesMap (fun s => (realizationDescendedCarrierIso P rank cover D i s).hom)
            (sig.totalArity op).inputs ≫ (D.obj i).obj.2.total op := by
  exact realization_operation_exists P rank cover D (sig.totalArity op).inputs
    (sig.totalArity op).output (fun i => (D.obj i).obj.2.total op) (by
      intro Y q i j p r hp hr
      simpa only [realizationTransitionCarrier, realizationCarrierDescentData, ObjectProperty.homMk, Category.assoc, realizationLocalCarrier_quasiCoherent] using (D.hom q p r hp hr).hom.2.preservesTotal op)

/-- Apply the operation descent API to a selected quantity symbol. -/
private theorem realization_quantity_operation_exists {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) (op : sig.Quantity) :
    ∃ a : tensorModules (fun s => (realizationDescendedRawCarrier P rank cover D s))
        (sig.quantityArity op).inputs ⟶ (realizationDescendedRawCarrier P rank cover D (sig.quantityArity op).output),
      ∀ i,
        ((tensorModulesPullbackIso (cover.f i)
            (fun s => (realizationDescendedRawCarrier P rank cover D s))
            (fun s => (realizationDescendedRawCarrier_quasiCoherent P rank cover D s)) (sig.quantityArity op).inputs).inv ≫
          (Scheme.Modules.pullback (cover.f i)).map a) ≫
            (realizationDescendedCarrierIso P rank cover D i (sig.quantityArity op).output).hom =
          tensorModulesMap (fun s => (realizationDescendedCarrierIso P rank cover D i s).hom)
            (sig.quantityArity op).inputs ≫ (D.obj i).obj.2.quantity op := by
  exact realization_operation_exists P rank cover D (sig.quantityArity op).inputs
    (sig.quantityArity op).output (fun i => (D.obj i).obj.2.quantity op) (by
      intro Y q i j p r hp hr
      simpa only [realizationTransitionCarrier, realizationCarrierDescentData, ObjectProperty.homMk, Category.assoc, realizationLocalCarrier_quasiCoherent] using (D.hom q p r hp hr).hom.2.preservesQuantity op)

/-- Primitive sheaf operations are descended from the original local
operations through the fully faithful module comparison. -/
abbrev realizationDescendedStructure {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) : QuasiCoherentSchemeTensorStructure X sig :=
  ⟨{ carrier s := (realizationDescendedRawCarrier P rank cover D s)
     total op := (realization_total_operation_exists P rank cover D op).choose
     quantity op := (realization_quantity_operation_exists P rank cover D op).choose },
    fun s => (realizationDescendedRawCarrier_quasiCoherent P rank cover D s)⟩

/-- Operation preservation is independent of the proof of quasi-coherence. -/
private theorem operation_preservation_change_qc_proof {X Y : Scheme.{u}} (f : Y ⟶ X)
    (E : sig.SortType → X.Modules) (h h' : ∀ s, IsQuasiCoherentModule (E s))
    (B : sig.SortType → Y.Modules) (e : ∀ s, (Scheme.Modules.pullback f).obj (E s) ≅ B s)
    (ss : List sig.SortType) (out : sig.SortType)
    (a : tensorModules E ss ⟶ E out) (b : tensorModules B ss ⟶ B out)
    (preserves : ((tensorModulesPullbackIso f E h ss).inv ≫ (Scheme.Modules.pullback f).map a) ≫
      (e out).hom = tensorModulesMap (fun s => (e s).hom) ss ≫ b) :
    ((tensorModulesPullbackIso f E h' ss).inv ≫ (Scheme.Modules.pullback f).map a) ≫
      (e out).hom = tensorModulesMap (fun s => (e s).hom) ss ≫ b := by
  have eq : h = h' := Subsingleton.elim _ _
  exact eq ▸ preserves

/-- Preserving the given primitive maps builds an actual pullback structure isomorphism. -/
private def schemePullbackStructureIsoOfOperations {X Y : Scheme.{u}} (f : Y ⟶ X)
    (E : sig.SortType → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s))
    (total : ∀ op : sig.Total, tensorModules E (sig.totalArity op).inputs ⟶ E (sig.totalArity op).output)
    (quantity : ∀ op : sig.Quantity,
      tensorModules E (sig.quantityArity op).inputs ⟶ E (sig.quantityArity op).output)
    (B : SchemeTensorStructure Y sig)
    (e : ∀ s, (Scheme.Modules.pullback f).obj (E s) ≅ B.carrier s)
    (ht : ∀ op : sig.Total,
      ((tensorModulesPullbackIso f E hE (sig.totalArity op).inputs).inv ≫
        (Scheme.Modules.pullback f).map (total op)) ≫ (e (sig.totalArity op).output).hom =
      tensorModulesMap (fun s => (e s).hom) (sig.totalArity op).inputs ≫ B.total op)
    (hq : ∀ op : sig.Quantity,
      ((tensorModulesPullbackIso f E hE (sig.quantityArity op).inputs).inv ≫
        (Scheme.Modules.pullback f).map (quantity op)) ≫ (e (sig.quantityArity op).output).hom =
      tensorModulesMap (fun s => (e s).hom) (sig.quantityArity op).inputs ≫ B.quantity op) :
    (schemeStructurePullback f
      (⟨{ carrier := E, total := total, quantity := quantity }, hE⟩ :
        QuasiCoherentSchemeTensorStructure X sig)).obj ≅ B :=
  schemeStructureIsoOfCarriers e ht hq

/-- The canonical carrier identifications preserve every descended
primitive operation on each original covering component. -/
def realizationDescendedStructureIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (i : cover.I₀) :
    (schemeStructurePullback (cover.f i) (realizationDescendedStructure P rank cover D)).obj ≅
      (D.obj i).obj.2 :=
  schemePullbackStructureIsoOfOperations (cover.f i)
    (fun s => (realizationDescendedRawCarrier P rank cover D s))
    (fun s => (realizationDescendedRawCarrier_quasiCoherent P rank cover D s))
    (fun op => (realization_total_operation_exists P rank cover D op).choose)
    (fun op => (realization_quantity_operation_exists P rank cover D op).choose)
    (D.obj i).obj.2 (realizationDescendedCarrierIso P rank cover D i)
    (fun op => (realization_total_operation_exists P rank cover D op).choose_spec i)
    (fun op => (realization_quantity_operation_exists P rank cover D op).choose_spec i)

/-- The original local comparison isomorphisms discharge rank and Law reflection. -/
private theorem realization_descended_property {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) :
    schemeRealizationProperty P rank (realizationDescendedBaseMap P rank cover D)
      (realizationDescendedStructure P rank cover D).obj := by
  apply (schemeRealizationProperty_iff_fppf_cover P rank cover
    (realizationDescendedBaseMap P rank cover D) (realizationDescendedStructure P rank cover D)).mpr
  intro i
  rw [realizationDescendedBaseMap_recovers]
  refine ⟨fun s => ?_, ?_⟩
  · exact ((D.obj i).property.1 s).ofIso
      (realizationDescendedCarrierIso P rank cover D i s).symm
  · exact (SatisfiesSchemeLaws.iff_of_iso P (D.obj i).obj.1.as
      (realizationDescendedStructureIso P rank cover D i)).mpr (D.obj i).property.2

/-- The descended realization retains the uniquely descended coefficient
map and the independently descended finite-rank sheaf structure. -/
def realizationDescendedObject {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) : allSchemeRealizations P rank X :=
  ⟨(Discrete.mk (realizationDescendedBaseMap P rank cover D),
    (realizationDescendedStructure P rank cover D).obj),
    realization_descended_property P rank cover D⟩

/-- Recover the local primitive structure and the original coefficient map together. -/
private def realizationDescendedObjectLocalIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (i : cover.I₀) :
    (allSchemeRealizationPullback P rank (cover.f i)).obj (realizationDescendedObject P rank cover D) ≅
      D.obj i := by
  refine ObjectProperty.isoMk _ (Iso.prod
    (eqToIso (congrArg Discrete.mk (realizationDescendedBaseMap_recovers P rank cover D i)))
    (schemePullbackStructureIsoOfOperations (cover.f i)
      (fun s => (realizationDescendedRawCarrier P rank cover D s))
      ((allSchemeToQuasiCoherent P rank X).obj (realizationDescendedObject P rank cover D)).property
      (fun op => (realization_total_operation_exists P rank cover D op).choose)
      (fun op => (realization_quantity_operation_exists P rank cover D op).choose)
      (D.obj i).obj.2 (realizationDescendedCarrierIso P rank cover D i) ?_ ?_))
  · intro op
    exact operation_preservation_change_qc_proof (cover.f i)
      (fun s => (realizationDescendedRawCarrier P rank cover D s))
      (fun s => (realizationDescendedRawCarrier_quasiCoherent P rank cover D s))
      ((allSchemeToQuasiCoherent P rank X).obj (realizationDescendedObject P rank cover D)).property
      (D.obj i).obj.2.carrier (realizationDescendedCarrierIso P rank cover D i)
      (sig.totalArity op).inputs (sig.totalArity op).output _ _
      ((realization_total_operation_exists P rank cover D op).choose_spec i)
  · intro op
    exact operation_preservation_change_qc_proof (cover.f i)
      (fun s => (realizationDescendedRawCarrier P rank cover D s))
      (fun s => (realizationDescendedRawCarrier_quasiCoherent P rank cover D s))
      ((allSchemeToQuasiCoherent P rank X).obj (realizationDescendedObject P rank cover D)).property
      (D.obj i).obj.2.carrier (realizationDescendedCarrierIso P rank cover D i)
      (sig.quantityArity op).inputs (sig.quantityArity op).output _ _
      ((realization_quantity_operation_exists P rank cover D op).choose_spec i)

/-- The recovering realization isomorphism retains the module comparison counit on each carrier. -/
private theorem realizationDescendedObjectLocalIso_onSort {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover)
    (i : cover.I₀) (s : sig.SortType) :
    (realizationDescendedObjectLocalIso P rank cover D i).hom.hom.2.onSort s =
      (realizationDescendedCarrierIso P rank cover D i s).hom := by
  rfl

/-- The carrier of the descended realization is the original descended module. -/
private def realizationDescendedObjectCarrierIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) :
    (allSchemeCarrierFunctor P rank X s).obj (realizationDescendedObject P rank cover D) ≅
      (⟨realizationDescendedRawCarrier P rank cover D s,
        realizationDescendedRawCarrier_quasiCoherent P rank cover D s⟩ :
          quasiCoherentModulesPseudofunctor.obj (.mk (op X))) :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- Compare the actual realization carrier with its original descent datum. -/
private def realizationDescendedObjectCarrierComparisonIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) (s : sig.SortType) :
    (fppfModuleComparison cover).obj
      ((allSchemeCarrierFunctor P rank X s).obj (realizationDescendedObject P rank cover D)) ≅
        realizationCarrierDescentData P rank cover D s :=
  (fppfModuleComparison cover).mapIso (realizationDescendedObjectCarrierIso P rank cover D s) ≪≫
    realizationDescendedCarrierComparisonIso P rank cover D s

/-- Restrict the realization carrier comparison to a covering component. -/
private def realizationDescendedObjectCarrierLocalIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover) (i : cover.I₀)
    (s : sig.SortType) :
    (Scheme.Modules.pullback (cover.f i)).obj (realizationDescendedRawCarrier P rank cover D s) ≅
      (D.obj i).obj.2.carrier s :=
  (ObjectProperty.ι _).mapIso ((fppfModuleDescentEvaluation cover i).mapIso
    (realizationDescendedObjectCarrierComparisonIso P rank cover D s))

/-- The realization comparison has the same underlying local carrier map. -/
private theorem realizationDescendedObjectCarrierLocalIso_hom {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover)
    (i : cover.I₀) (s : sig.SortType) :
    (realizationDescendedObjectCarrierLocalIso P rank cover D i s).hom =
      (realizationDescendedCarrierIso P rank cover D i s).hom := by
  change (Scheme.Modules.pullback (cover.f i)).map (𝟙 _) ≫
    (realizationDescendedCarrierIso P rank cover D i s).hom = _
  simp only [(Scheme.Modules.pullback (cover.f i)).map_id, Category.id_comp]

/-- The recovering isomorphisms respect every transition on the original overlap test objects. -/
private theorem realizationDescendedObjectLocalIso_comm {X Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P rank cover)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (allSchemeRealizationPullback P rank p).map (realizationDescendedObjectLocalIso P rank cover D i).hom ≫
        D.hom q p r hp hr =
      ((fppfRealizationComparison P rank cover).obj (realizationDescendedObject P rank cover D)).hom q p r hp hr ≫
        (allSchemeRealizationPullback P rank r).map (realizationDescendedObjectLocalIso P rank cover D j).hom := by
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    change (Scheme.Modules.pullback p).map
        ((realizationDescendedObjectLocalIso P rank cover D i).hom.hom.2.onSort s) ≫
          (D.hom q p r hp hr).hom.2.onSort s =
      (((fppfRealizationComparison P rank cover).obj (realizationDescendedObject P rank cover D)).hom q p r hp hr).hom.2.onSort s ≫
        (Scheme.Modules.pullback r).map
          ((realizationDescendedObjectLocalIso P rank cover D j).hom.hom.2.onSort s)
    rw [realizationDescendedObjectLocalIso_onSort, realizationDescendedObjectLocalIso_onSort,
      realization_canonical_hom_carrier P rank cover.f (realizationDescendedObject P rank cover D) q p r hp hr s]
    have h := moduleDescentMap_raw_comm cover
      (realizationDescendedObjectCarrierComparisonIso P rank cover D s).hom q p r hp hr
    change (Scheme.Modules.pullback p).map
        (realizationDescendedObjectCarrierLocalIso P rank cover D i s).hom ≫
          (D.hom q p r hp hr).hom.2.onSort s =
      (((fppfModuleComparison cover).obj
        ((allSchemeCarrierFunctor P rank X s).obj (realizationDescendedObject P rank cover D))).hom q p r hp hr).hom ≫
        (Scheme.Modules.pullback r).map (realizationDescendedObjectCarrierLocalIso P rank cover D j s).hom at h
    rw [realizationDescendedObjectCarrierLocalIso_hom, realizationDescendedObjectCarrierLocalIso_hom] at h
    exact h

/-- Construct a descent-data isomorphism with specified overlap proofs; abstraction keeps canonical data opaque during type checking. -/
private def descentIsoOfExplicitComm {C : Type*} [Category C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {X : C} {I : Type*} {U : I → C}
    {f : ∀ i, U i ⟶ X} {D E : F.DescentData f} (e : ∀ i, D.obj i ≅ E.obj i)
    (comm : ∀ {Y : C} (q : Y ⟶ X) {i j : I} (p : Y ⟶ U i) (r : Y ⟶ U j)
      (hp : p ≫ f i = q) (hr : r ≫ f j = q),
      (F.map p.op.toLoc).toFunctor.map (e i).hom ≫ E.hom q p r hp hr =
        D.hom q p r hp hr ≫ (F.map r.op.toLoc).toFunctor.map (e j).hom) : D ≅ E :=
  DescentData.isoMk e (by
    intro Y q i j p r hp hr
    exact comm q p r hp hr)

/-- The descended object recovers the original structured datum on every
original component and every overlap, through the canonical comparison. -/
def realizationDescendedComparisonIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P rank cover) :
    (fppfRealizationComparison P rank cover).obj (realizationDescendedObject P rank cover D) ≅ D :=
  descentIsoOfExplicitComm (realizationDescendedObjectLocalIso P rank cover D)
    (realizationDescendedObjectLocalIso_comm P rank cover D)

/-- Effectivity of objects follows from module descent for carriers and
primitive maps, reflection of rank and Laws, and descent of the base map. -/
theorem fppfRealizationComparison_essSurj {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P rank cover).EssSurj where
  mem_essImage D := ⟨realizationDescendedObject P rank cover D,
    ⟨realizationDescendedComparisonIso P rank cover D⟩⟩

/-- Effective descent in Lemma 6.2 for objects and all compatible maps,
for every fppf family of every scheme, at an arbitrary index universe. -/
theorem fppfRealizationComparison_isEquivalence {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P rank cover).IsEquivalence := by
  let ff := fppfRealizationComparison_fullyFaithful P rank cover
  exact ⟨ff.faithful, ff.full, fppfRealizationComparison_essSurj P rank cover⟩

/-- The original comparison on a Zariski open cover in Lemma 6.2 is an
equivalence, retaining all maps and the actual overlap pullbacks. -/
theorem zariskiRealizationComparison_isEquivalence {X : Scheme.{u}}
    (cover : Scheme.OpenCover.{v} X) :
    ((schemeRealizationsPseudofunctor P rank).toDescentData cover.f).IsEquivalence := by
  let fppf : FppfCover.{u,v} X := cover.changeProp (fun i => by
    letI : IsOpenImmersion (cover.f i) := cover.map_prop i
    exact ⟨inferInstanceAs (Flat (cover.f i)),
      inferInstanceAs (LocallyOfFinitePresentation (cover.f i))⟩)
  exact fppfRealizationComparison_isEquivalence P rank fppf

/-- The full realization categories satisfy fppf descent on all schemes. -/
theorem schemeRealizations_isFppfStack :
    (schemeRealizationsPseudofunctor P rank).IsStack fppfTopology := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun X => inferInstanceAs (LocallyOfFinitePresentation (𝟙 X)) }
  apply IsStack.of_precoverage (J := Scheme.precoverage FppfComponent)
  intro X R hR
  let cover : FppfCover.{u,u+1} X :=
    ⟨R.preZeroHypercover, R.presieve₀_preZeroHypercover.symm ▸ hR⟩
  have eq : cover.presieve₀ = R := R.presieve₀_preZeroHypercover
  rw [← eq]
  exact ((schemeRealizationsPseudofunctor P rank).isStackFor_ofArrows_iff cover.f).2
    (fppfRealizationComparison_isEquivalence P rank cover)

/-- The full realization categories satisfy Zariski descent on all schemes. -/
theorem schemeRealizations_isZariskiStack :
    (schemeRealizationsPseudofunctor P rank).IsStack Scheme.zariskiTopology := by
  apply IsStack.of_precoverage (J := Scheme.zariskiPrecoverage)
  intro X R hR
  let cover : Scheme.OpenCover.{u+1} X :=
    ⟨R.preZeroHypercover, R.presieve₀_preZeroHypercover.symm ▸ hR⟩
  have eq : cover.presieve₀ = R := R.presieve₀_preZeroHypercover
  rw [← eq]
  exact ((schemeRealizationsPseudofunctor P rank).isStackFor_ofArrows_iff cover.f).2
    (zariskiRealizationComparison_isEquivalence P rank cover)

/-- The maximal subgroupoid `Real_n` of Definition 6.1 is an fppf stack
(Lemma 6.2), with the actual map to `Spec k` retained in each object. -/
theorem schemeRealizationCore_isFppfStack :
    (schemeRealizationCorePseudofunctor P rank).IsStack fppfTopology := by
  letI := schemeRealizations_isFppfStack P rank
  exact corePseudofunctor_isStack (schemeRealizationsPseudofunctor P rank) fppfTopology

/-- Invertible components of a compatible descent map give an inverse in the descent category. -/
private theorem descentMap_isIso_of_components {C : Type*} [Category C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {X : C} {I : Type*} {U : I → C}
    {f : ∀ i, U i ⟶ X} {D E : F.DescentData f} (m : D ⟶ E)
    (h : ∀ i, IsIso (m.hom i)) : IsIso m := by
  let e : D ≅ E := DescentData.isoMk (fun i => by
    letI := h i
    exact asIso (m.hom i)) (by
      intro Y q i j p r hp hr
      exact m.comm q p r hp hr)
  have he : e.hom = m := DescentData.hom_ext fun i => rfl
  rw [← he]
  exact e.isIso_hom

/-- Local inverse maps descend uniquely through full faithfulness of the
structured comparison. Thus a preserving map is invertible precisely
when all its restrictions to an fppf cover are invertible. This is the
intermediate assertion used to pass from all maps to the maximal cores. -/
theorem schemeRealizationMap_isIso_iff_fppf {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {A B : allSchemeRealizations P rank X}
    (m : A ⟶ B) :
    IsIso m ↔ ∀ i, IsIso ((allSchemeRealizationPullback P rank (cover.f i)).map m) := by
  constructor
  · intro h i
    letI := h
    infer_instance
  · intro locally
    letI := realizationComparison_full P rank cover
    letI := realizationComparison_faithful P rank cover
    let F := fppfRealizationComparison P rank cover
    haveI : IsIso (F.map m) := descentMap_isIso_of_components (F.map m) locally
    exact isIso_of_reflects_iso m F

/-- The maximal subgroupoids have effective descent over every original
fppf family; the comparison is the canonical restriction functor. -/
theorem fppfRealizationCoreComparison_isEquivalence {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) :
    ((schemeRealizationCorePseudofunctor P rank).toDescentData cover.f).IsEquivalence := by
  letI := fppfRealizationComparison_isEquivalence P rank cover
  exact coreComparison_isEquivalence (schemeRealizationsPseudofunctor P rank) cover.f

/-- Written Law satisfaction is reflected by an fppf covering family.
The pullback structures are the actual tensor-sheaf structures, and the
base map on each covering component is its actual composite. -/
theorem satisfiesSchemeLaws_of_fppf {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (b : X ⟶ Spec (CommRingCat.of k))
    (A : QuasiCoherentSchemeTensorStructure X sig)
    (h : ∀ i, SatisfiesSchemeLaws P (cover.f i ≫ b)
      (schemeStructurePullback (cover.f i) A).obj) :
    SatisfiesSchemeLaws P b A.obj := by
  exact satisfiesSchemeLaws_of_fppf_cover P cover b A h

/-- In the ambient quasi-coherent module category, the realization
property is local for fppf covers: finite local freeness, prescribed rank
and both written Law families descend. Quasi-coherence is the ambient
input for this auxiliary reflection statement, discharged by the carrier
category when applying structured descent to realizations. -/
theorem schemeRealizationProperty_iff_fppf {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (b : X ⟶ Spec (CommRingCat.of k))
    (A : QuasiCoherentSchemeTensorStructure X sig) :
    schemeRealizationProperty P rank b A.obj ↔
      ∀ i, schemeRealizationProperty P rank (cover.f i ≫ b)
        (schemeStructurePullback (cover.f i) A).obj := by
  exact schemeRealizationProperty_iff_fppf_cover P rank cover b A

section DeclarationRestriction

variable {small large : Signature.{u}}

/-- Ordered module tensors commute with renaming sorts. This is the
input comparison for Chapter 3 declaration restriction. -/
def tensorModulesReindexIso {S T : Type u} {X : Scheme.{u}} (f : S → T)
    (E : T → X.Modules) : (ss : List S) →
    tensorModules (fun s => E (f s)) ss ≅ tensorModules E (ss.map f)
  | [] => Iso.refl _
  | _s :: ss => tensorModuleIso (Iso.refl _) (tensorModulesReindexIso f E ss)

/-- Reindexing the ordered inputs is natural in all carrier maps. -/
theorem tensorModulesReindexIso_naturality {S T : Type u} {X : Scheme.{u}}
    (f : S → T) {E F : T → X.Modules} (m : ∀ t, E t ⟶ F t) (ss : List S) :
    tensorModulesMap (fun s => m (f s)) ss ≫ (tensorModulesReindexIso f F ss).hom =
      (tensorModulesReindexIso f E ss).hom ≫ tensorModulesMap m (ss.map f) := by
  induction ss with
  | nil => simp [tensorModulesReindexIso, tensorModulesMap]
  | cons s ss ih =>
    change tensorModuleMap (m (f s)) (tensorModulesMap (fun s => m (f s)) ss) ≫
      tensorModuleMap (𝟙 _) (tensorModulesReindexIso f F ss).hom =
      tensorModuleMap (𝟙 _) (tensorModulesReindexIso f E ss).hom ≫
        tensorModuleMap (m (f s)) (tensorModulesMap m (ss.map f))
    rw [← tensorModuleMap_comp, ← tensorModuleMap_comp]
    simp only [Category.comp_id, Category.id_comp, ih]

/-- Restrict a primitive sheaf operation through the actual arity equation.
Implementation notes: the finite tensor comparison keeps the ordered
input positions, and equality transport handles the declared output sort. -/
def schemeOperationRestriction {S T : Type u} {X : Scheme.{u}} (f : S → T)
    (E : T → X.Modules) {a : Arity S} {b : Arity T}
    (shape : ⟨a.inputs.map f, f a.output⟩ = b)
    (q : tensorModules E b.inputs ⟶ E b.output) :
    tensorModules (fun s => E (f s)) a.inputs ⟶ E (f a.output) := by
  subst b
  exact (tensorModulesReindexIso f E a.inputs).hom ≫ q

/-- The reindexed primitive diagram is the original preserving diagram
precomposed with the ordered-input comparison. -/
theorem schemeOperationRestriction_preserves {S T : Type u} {X : Scheme.{u}}
    (f : S → T) {E F : T → X.Modules} (m : ∀ t, E t ⟶ F t)
    {a : Arity S} {b : Arity T} (shape : ⟨a.inputs.map f, f a.output⟩ = b)
    (q : tensorModules E b.inputs ⟶ E b.output)
    (r : tensorModules F b.inputs ⟶ F b.output)
    (h : q ≫ m b.output = tensorModulesMap m b.inputs ≫ r) :
    schemeOperationRestriction f E shape q ≫ m (f a.output) =
      tensorModulesMap (fun s => m (f s)) a.inputs ≫ schemeOperationRestriction f F shape r := by
  subst b
  change ((tensorModulesReindexIso f E a.inputs).hom ≫ q) ≫ m (f a.output) =
    tensorModulesMap (fun s => m (f s)) a.inputs ≫
      ((tensorModulesReindexIso f F a.inputs).hom ≫ r)
  rw [Category.assoc, h, ← Category.assoc, ← tensorModulesReindexIso_naturality,
    Category.assoc]

/-- Restrict the primitive sheaf structure along the Chapter 3 signature
map. Implementation notes: carrier sheaves are reindexed by the actual
sort map; ordered tensor inputs use the induced reindexing comparison. -/
@[simps carrier]
def schemeStructureRestriction (names : SignatureNames small large)
    {X : Scheme.{u}} (A : SchemeTensorStructure X large) :
    SchemeTensorStructure X small where
  carrier s := A.carrier (names.onSort s)
  total op := schemeOperationRestriction names.onSort A.carrier (names.totalArity op)
    (A.total (names.onTotal op))
  quantity q := schemeOperationRestriction names.onSort A.carrier (names.quantityArity q)
    (A.quantity (names.onQuantity q))

/-- Signature restriction on all primitive structure-preserving maps.
Implementation notes: the carrier maps are retained at the selected sorts. -/
@[simps onSort]
def schemeStructureRestrictionMap (names : SignatureNames small large)
    {X : Scheme.{u}} {A B : SchemeTensorStructure X large} (m : A ⟶ B) :
    schemeStructureRestriction names A ⟶ schemeStructureRestriction names B where
  onSort s := m.onSort (names.onSort s)
  preservesTotal op := schemeOperationRestriction_preserves names.onSort m.onSort
    (names.totalArity op) _ _ (m.preservesTotal (names.onTotal op))
  preservesQuantity q := schemeOperationRestriction_preserves names.onSort m.onSort
    (names.quantityArity q) _ _ (m.preservesQuantity (names.onQuantity q))

/-- The actual sheaf-data restriction functor associated to a declaration
signature map. Implementation notes: it retains every preserving map. -/
@[simps]
def schemeStructureRestrictionFunctor (names : SignatureNames small large)
    (X : Scheme.{u}) : SchemeTensorStructure X large ⥤ SchemeTensorStructure X small where
  obj := schemeStructureRestriction names
  map := schemeStructureRestrictionMap names
  map_id _ := SchemeTensorStructure.Hom.ext fun _ => rfl
  map_comp _ _ := SchemeTensorStructure.Hom.ext fun _ => rfl

/-- Restriction to selected sorts preserves quasi-coherence of the actual
carriers. Implementation notes: this is the full-subcategory restriction
of the raw primitive-data functor, with every preserving map retained. -/
@[simps]
def quasiCoherentSchemeStructureRestrictionFunctor (names : SignatureNames small large)
    (X : Scheme.{u}) :
    QuasiCoherentSchemeTensorStructure X large ⥤ QuasiCoherentSchemeTensorStructure X small where
  obj A := ⟨schemeStructureRestriction names A.obj, fun s => A.property (names.onSort s)⟩
  map m := ObjectProperty.homMk (schemeStructureRestrictionMap names m.hom)
  map_id _ := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => rfl)

/-- The ordered-input reindexing comparison commutes with actual sheaf
pullback. Its proof uses the binary tensor pullback naturality. -/
theorem tensorModulesReindexIso_pullback {S T : Type u} {X Y : Scheme.{u}}
    (f : Y ⟶ X) (r : S → T) (E : T → X.Modules)
    (h : ∀ t, IsQuasiCoherentModule (E t)) (ss : List S) :
    (Scheme.Modules.pullback f).map (tensorModulesReindexIso r E ss).hom ≫
        (tensorModulesPullbackIso f E h (ss.map r)).hom =
      (tensorModulesPullbackIso f (fun s => E (r s)) (fun s => h (r s)) ss).hom ≫
        (tensorModulesReindexIso r (fun t => (Scheme.Modules.pullback f).obj (E t)) ss).hom := by
  induction ss with
  | nil =>
    change (Scheme.Modules.pullback f).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [(Scheme.Modules.pullback f).map_id, Category.id_comp, Category.comp_id]
    rfl
  | cons s ss ih =>
    change (Scheme.Modules.pullback f).map
        (tensorModuleMap (𝟙 _) (tensorModulesReindexIso r E ss).hom) ≫
      (pullbackTensorMap f (E (r s)) (tensorModules E (ss.map r)) ≫
        tensorModuleMap (𝟙 _) (tensorModulesPullbackIso f E h (ss.map r)).hom) =
      (pullbackTensorMap f (E (r s)) (tensorModules (fun s => E (r s)) ss) ≫
        tensorModuleMap (𝟙 _)
          (tensorModulesPullbackIso f (fun s => E (r s)) (fun s => h (r s)) ss).hom) ≫
      tensorModuleMap (𝟙 _)
        (tensorModulesReindexIso r (fun t => (Scheme.Modules.pullback f).obj (E t)) ss).hom
    rw [← Category.assoc, pullbackTensorMap_naturality]
    simp only [Category.assoc]
    rw [← tensorModuleMap_comp, ← tensorModuleMap_comp]
    simp only [(Scheme.Modules.pullback f).map_id, Category.comp_id, ih]

/-- Inverse form of the ordered-input pullback comparison, used to
transport primitive operations rather than carrier tensors. -/
theorem tensorModulesReindexIso_pullback_inv {S T : Type u} {X Y : Scheme.{u}}
    (f : Y ⟶ X) (r : S → T) (E : T → X.Modules)
    (h : ∀ t, IsQuasiCoherentModule (E t)) (ss : List S) :
    (tensorModulesReindexIso r (fun t => (Scheme.Modules.pullback f).obj (E t)) ss).hom ≫
        (tensorModulesPullbackIso f E h (ss.map r)).inv =
      (tensorModulesPullbackIso f (fun s => E (r s)) (fun s => h (r s)) ss).inv ≫
        (Scheme.Modules.pullback f).map (tensorModulesReindexIso r E ss).hom := by
  apply (cancel_epi
    (tensorModulesPullbackIso f (fun s => E (r s)) (fun s => h (r s)) ss).hom).1
  rw [← Category.assoc, ← tensorModulesReindexIso_pullback, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Actual sheaf pullback and arity reindexing induce the same primitive
operation. The only hypotheses are quasi-coherence of the input carriers. -/
theorem schemeOperationRestriction_pullback {S T : Type u} {X Y : Scheme.{u}}
    (f : Y ⟶ X) (r : S → T) (E : T → X.Modules)
    (h : ∀ t, IsQuasiCoherentModule (E t))
    {a : Arity S} {b : Arity T} (shape : ⟨a.inputs.map r, r a.output⟩ = b)
    (q : tensorModules E b.inputs ⟶ E b.output) :
    schemeOperationRestriction r (fun t => (Scheme.Modules.pullback f).obj (E t)) shape
      ((tensorModulesPullbackIso f E h b.inputs).inv ≫ (Scheme.Modules.pullback f).map q) =
    (tensorModulesPullbackIso f (fun s => E (r s)) (fun s => h (r s)) a.inputs).inv ≫
      (Scheme.Modules.pullback f).map (schemeOperationRestriction r E shape q) := by
  subst b
  change (tensorModulesReindexIso r (fun t => (Scheme.Modules.pullback f).obj (E t)) a.inputs).hom ≫
      ((tensorModulesPullbackIso f E h (a.inputs.map r)).inv ≫
        (Scheme.Modules.pullback f).map q) =
    (tensorModulesPullbackIso f (fun s => E (r s)) (fun s => h (r s)) a.inputs).inv ≫
      (Scheme.Modules.pullback f).map ((tensorModulesReindexIso r E a.inputs).hom ≫ q)
  rw [Functor.map_comp, ← Category.assoc, tensorModulesReindexIso_pullback_inv, Category.assoc]

/-- Restricting primitive data before or after pullback gives the same
operations on their identical carrier sheaves. -/
theorem schemeStructureRestriction_pullback_total (names : SignatureNames small large)
    {X Y : Scheme.{u}} (f : Y ⟶ X) (A : QuasiCoherentSchemeTensorStructure X large)
    (op : small.Total) :
    (schemeStructurePullback f
      ((quasiCoherentSchemeStructureRestrictionFunctor names X).obj A)).obj.total op =
      (schemeStructureRestriction names (schemeStructurePullback f A).obj).total op :=
  (schemeOperationRestriction_pullback f names.onSort A.obj.carrier A.property
    (names.totalArity op) (A.obj.total (names.onTotal op))).symm

/-- Quantity operations use the same ordered-input pullback comparison
as total primitives. -/
theorem schemeStructureRestriction_pullback_quantity (names : SignatureNames small large)
    {X Y : Scheme.{u}} (f : Y ⟶ X) (A : QuasiCoherentSchemeTensorStructure X large)
    (q : small.Quantity) :
    (schemeStructurePullback f
      ((quasiCoherentSchemeStructureRestrictionFunctor names X).obj A)).obj.quantity q =
      (schemeStructureRestriction names (schemeStructurePullback f A).obj).quantity q :=
  (schemeOperationRestriction_pullback f names.onSort A.obj.carrier A.property
    (names.quantityArity q) (A.obj.quantity (names.onQuantity q))).symm

/-- The Chapter 3 declaration direction commutes with arbitrary
coefficient-direction sheaf pullback, naturally in all preserving maps. -/
def schemeStructureRestrictionPullbackIso (names : SignatureNames small large)
    {X Y : Scheme.{u}} (f : Y ⟶ X) :
    quasiCoherentSchemeStructureRestrictionFunctor names X ⋙ schemeStructurePullbackFunctor f ≅
      schemeStructurePullbackFunctor f ⋙ quasiCoherentSchemeStructureRestrictionFunctor names Y :=
  NatIso.ofComponents (fun A =>
    { hom := ObjectProperty.homMk
        { onSort := fun _ => 𝟙 _
          preservesTotal := fun op => by
            rw [tensorModulesMap_id, Category.id_comp, Category.comp_id]
            exact schemeStructureRestriction_pullback_total names f A op
          preservesQuantity := fun q => by
            rw [tensorModulesMap_id, Category.id_comp, Category.comp_id]
            exact schemeStructureRestriction_pullback_quantity names f A q }
      inv := ObjectProperty.homMk
        { onSort := fun _ => 𝟙 _
          preservesTotal := fun op => by
            rw [tensorModulesMap_id, Category.id_comp, Category.comp_id]
            exact (schemeStructureRestriction_pullback_total names f A op).symm
          preservesQuantity := fun q => by
            rw [tensorModulesMap_id, Category.id_comp, Category.comp_id]
            exact (schemeStructureRestriction_pullback_quantity names f A q).symm }
      hom_inv_id := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => Category.id_comp _)
      inv_hom_id := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => Category.id_comp _) })
    (by
      intro A B m
      apply ObjectProperty.hom_ext
      apply SchemeTensorStructure.Hom.ext
      intro s
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Pure ordered tensor sections retain every renamed variable position.
This comparison connects Chapter 3 restriction with actual section semantics. -/
theorem pureTensorSections_reindex {S T : Type u} {X : Scheme.{u}} (r : S → T)
    (E : T → X.Modules) (U : X.Opens) (ss : List S)
    (x : ∀ i : TensorPosition ss, (E (r i.1)).val.obj (op U)) :
    (tensorModulesReindexIso r E ss).hom.val.app (op U)
        (pureTensorSections (fun s => E (r s)) U ss x) =
      pureTensorSections E U (ss.map r)
        (fun i => Var.reindex (C := fun t => ((E t).val.obj (op U) : Type u))
          r (fun j => x ⟨_, j⟩) i.2) := by
  induction ss with
  | nil =>
    change pureTensorSections (fun s => E (r s)) U [] x = pureTensorSections E U [] _
    rw [pureTensorSections_nil, pureTensorSections_nil]
  | cons s ss ih =>
    change (tensorModuleMap (𝟙 _) (tensorModulesReindexIso r E ss).hom).val.app (op U)
      (pureTensorSections (fun s => E (r s)) U (s :: ss) x) =
      pureTensorSections E U (r s :: ss.map r) _
    rw [pureTensorSections_cons, pureTensorSections_cons, sectionTensorMap_naturality, ih]
    rfl

/-- The section interpretation of a reindexed sheaf operation is the
same operation on the original typed tuple of section arguments. -/
theorem sectionOperation_restriction {S T : Type u} {X : Scheme.{u}} (r : S → T)
    (E : T → X.Modules) (U : X.Opens) {a : Arity S} {b : Arity T}
    (shape : ⟨a.inputs.map r, r a.output⟩ = b)
    (q : tensorModules E b.inputs ⟶ E b.output)
    (x : ∀ i : TensorPosition a.inputs, (E (r i.1)).val.obj (op U)) :
    sectionOperation (fun s => E (r s)) U a (schemeOperationRestriction r E shape q) x =
      cast (congrArg (fun b : Arity T => ((E b.output).val.obj (op U) : Type u)) shape.symm)
        (sectionOperation E U b q
          (reindexedTensorArguments (R := Γ(X, U)) r (fun t => (E t).val.obj (op U)) shape x)) := by
  subst b
  rw [reindexedTensorArguments_eq_reindex]
  change q.val.app (op U)
      ((tensorModulesReindexIso r E a.inputs).hom.val.app (op U)
        (pureTensorSections (fun s => E (r s)) U a.inputs x)) = _
  rw [pureTensorSections_reindex]
  rfl

/-- Reading actual sections commutes with declaration restriction. This
bridges the sheaf construction to the established module Law semantics. -/
theorem sectionsStructure_restriction (names : SignatureNames small large)
    {X : Scheme.{u}} (A : SchemeTensorStructure X large) (U : X.Opens) :
    sectionsStructure (schemeStructureRestriction names A) U =
      (sectionsStructure A U).restrict names := by
  change (⟨_, _, _⟩ : TensorStructure Γ(X, U) small) = ⟨_, _, _⟩
  congr 1
  · funext op
    apply MultilinearMap.ext
    intro x
    change (sectionsStructure (schemeStructureRestriction names A) U).total op x =
      ((sectionsStructure A U).restrict names).total op x
    rw [TensorStructure.restrict_total_apply]
    exact sectionOperation_restriction names.onSort A.carrier U (names.totalArity op) _ x
  · funext q
    apply MultilinearMap.ext
    intro x
    change (sectionsStructure (schemeStructureRestriction names A) U).quantity q x =
      ((sectionsStructure A U).restrict names).quantity q x
    rw [TensorStructure.restrict_quantity_apply]
    exact sectionOperation_restriction names.onSort A.carrier U (names.quantityArity q) _ x

/-- Syntactically rename a written Law presentation along a signature map.
Implementation notes: the symbol indices are retained, input/output
sorts are mapped, and each actual expression is renamed recursively.
No semantic Law-preservation assumption is a field of this data. -/
@[simps tensorIndex polynomialIndex inputs output]
def mapLawPresentation (names : SignatureNames small large)
    (Q : AffineLawPresentation k small) : AffineLawPresentation k large where
  tensorIndex := Q.tensorIndex
  tensorLaw i := (Q.tensorLaw i).rename names
  polynomialIndex := Q.polynomialIndex
  inputs i := (Q.inputs i).map names.onSort
  output i := names.onSort (Q.output i)
  polynomialLaw i := (Q.polynomialLaw i).rename names

/-- The actual syntactic renaming interprets the same written Laws after
restriction of primitive sheaf data. This supplies declaration restriction
without taking the desired semantic conclusion as an input certificate. -/
theorem satisfiesSchemeLaws_restriction (names : SignatureNames small large)
    (Q : AffineLawPresentation k small) {X : Scheme.{u}}
    (b : X ⟶ Spec (CommRingCat.of k)) (A : SchemeTensorStructure X large) :
    SatisfiesSchemeLaws (mapLawPresentation names Q) b A ↔
      SatisfiesSchemeLaws Q b (schemeStructureRestriction names A) := by
  unfold SatisfiesSchemeLaws
  apply forall_congr'
  intro U
  rw [sectionsStructure_restriction]
  apply and_congr
  · apply forall_congr'
    intro i
    change (((Q.tensorLaw i).rename names).mapScalars (sectionBaseMap b U.1)).holds
        (sectionsStructure A U.1) ↔
      ((Q.tensorLaw i).mapScalars (sectionBaseMap b U.1)).holds
        ((sectionsStructure A U.1).restrict names)
    rw [← TensorLaw.rename_mapScalars]
    exact TensorLaw.holds_rename_iff names _ _
  · apply forall_congr'
    intro i
    exact PolynomialLaw.Holds_rename_iff names (Q.polynomialLaw i)
      (sectionBaseMap b U.1) (sectionsStructure A U.1)

/-- Restriction of a written Law family acts on finite locally free
realizations of its renamed ambient family.
Implementation notes: ranks are reindexed by the same actual sort map. -/
def schemeDeclarationRestriction (names : SignatureNames small large)
    (Q : AffineLawPresentation k small) (n : large.SortType → ℕ)
    {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) :
    SchemeRealization (mapLawPresentation names Q) n b ⥤
      SchemeRealization Q (n ∘ names.onSort) b where
  obj A := ⟨schemeStructureRestriction names A.obj,
    ⟨fun s => A.property.1 (names.onSort s),
      (satisfiesSchemeLaws_restriction names Q b A.obj).mp A.property.2⟩⟩
  map m := ObjectProperty.homMk (schemeStructureRestrictionMap names m.hom)
  map_id A := ObjectProperty.hom_ext _
    ((schemeStructureRestrictionFunctor names X).map_id A.obj)
  map_comp m n := ObjectProperty.hom_ext _
    ((schemeStructureRestrictionFunctor names X).map_comp m.hom n.hom)

/-- Declaration restriction and coefficient-direction pullback commute on
the full realization categories, naturally in every structure-preserving
map. Both sides use the same composite base map. -/
def schemeDeclarationRestrictionPullbackIso (names : SignatureNames small large)
    (Q : AffineLawPresentation k small) (n : large.SortType → ℕ)
    {X Y : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) :
    schemeDeclarationRestriction names Q n b ⋙
        schemeRealizationPullback Q (n ∘ names.onSort) b f ≅
      schemeRealizationPullback (mapLawPresentation names Q) n b f ⋙
        schemeDeclarationRestriction names Q n (f ≫ b) :=
  NatIso.ofComponents (fun A =>
    { hom := ObjectProperty.homMk
        ((schemeStructureRestrictionPullbackIso names f).hom.app
          ((schemeRealizationToQuasiCoherent (mapLawPresentation names Q) n b).obj A)).hom
      inv := ObjectProperty.homMk
        ((schemeStructureRestrictionPullbackIso names f).inv.app
          ((schemeRealizationToQuasiCoherent (mapLawPresentation names Q) n b).obj A)).hom
      hom_inv_id := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => Category.id_comp _)
      inv_hom_id := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => Category.id_comp _) })
    (by
      intro A B m
      apply ObjectProperty.hom_ext
      apply SchemeTensorStructure.Hom.ext
      intro s
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The Chapter 3 selected declaration inclusion uses the same natural
commutation comparison on the actual module-sheaf data. -/
def selectedDeclarationRestrictionPullbackIso {Q : PrimitivePresentation.{u}}
    {U V : DeclarationContext Q} (h : U ≤ V) {X Y : Scheme.{u}} (f : Y ⟶ X) :
    quasiCoherentSchemeStructureRestrictionFunctor (DeclarationContext.Selected.namesOfLE h) X ⋙
        schemeStructurePullbackFunctor f ≅
      schemeStructurePullbackFunctor f ⋙
        quasiCoherentSchemeStructureRestrictionFunctor (DeclarationContext.Selected.namesOfLE h) Y :=
  schemeStructureRestrictionPullbackIso (DeclarationContext.Selected.namesOfLE h) f

end DeclarationRestriction

end

end SHIGURE.RealizationFamilies
