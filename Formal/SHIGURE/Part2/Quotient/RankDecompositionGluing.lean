import Formal.SHIGURE.Part2.Quotient.RankDecompositionGeometry
import Formal.SHIGURE.Part2.Families.StructuredDescent

/-! # Effective gluing without a constant-rank requirement

The actual realization category has effective descent even when its finite
locally free carriers have varying ranks. This supplies the carrier-and-operation
gluing used for the arbitrary disjoint clopen rank partition of Chapter 6.4.

## Implementation notes

The comparison uses actual quasi-coherent module descent, then descends every
ordered tensor operation and reflects the written Laws and finite local freeness.
The rank is not inserted as a descent hypothesis: each sort's finite local
freeness is reflected independently. Restricting the constant-rank comparison
would fail for a cover with different ranks on different components.
-/

namespace SHIGURE.RealizationFamilies.Quotient.RankGluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor Opposite SchemeDescent

noncomputable section
universe u v
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig)
variable {X Y : Scheme.{u}}

/-- Forget to the actual quasi-coherent carrier at one sort.
Implementation notes: finite local freeness discharges quasi-coherence,
and every underlying map is the original module-sheaf map. No universe
lifting is necessary for this connection to the existing module fiber. -/
@[simps]
def allSchemeCarrierFunctor (P : AffineLawPresentation k sig)
    (X : Scheme.{u}) (s : sig.SortType) :
    UnrankedRealization P X ⥤
      quasiCoherentModulesPseudofunctor.obj (.mk (op X)) where
  obj A := ⟨A.obj.2.carrier s, (A.property.1 s).quasiCoherent⟩
  map m := ObjectProperty.homMk (m.hom.2.onSort s)
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

/-- The carrier forgetful functor commutes with the actual module-sheaf
pullback. Both sides retain the same sheaf and the same maps. -/
def allSchemeCarrierPullbackIso (P : AffineLawPresentation k sig)
    (f : Y ⟶ X) (s : sig.SortType) :
    unrankedPullback P f ⋙ allSchemeCarrierFunctor P Y s ≅
      allSchemeCarrierFunctor P X s ⋙
        (quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (Iso.refl _)) (by
    intro A B m
    apply ObjectProperty.hom_ext
    change (Scheme.Modules.pullback f).map (m.hom.2.onSort s) ≫ 𝟙 _ =
      𝟙 _ ≫ (Scheme.Modules.pullback f).map (m.hom.2.onSort s)
    simp)

/-- The structured pseudofunctor forgets to the existing quasi-coherent
module pseudofunctor at each sort. Implementation notes: fiber maps and
their naturality are the actual carrier functor and sheaf pullback; this
connection lets structured descent reuse the existing module descent. -/
def schemeCarrierStrongTrans (s : sig.SortType) :
    StrongTrans (unrankedStructuresPseudofunctor P)
      quasiCoherentModulesPseudofunctor where
  app X := (allSchemeCarrierFunctor P X.as.unop s).toCatHom
  naturality f := Cat.Hom.isoMk (allSchemeCarrierPullbackIso P f.as.unop s)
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

/-- The actual realization descent category of Lemma 6.2 over an fppf
family, with all structure-preserving maps between descent data. -/
abbrev FppfRealizationDescentData {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :=
  (unrankedStructuresPseudofunctor P).DescentData cover.f


open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

/-- Carrier projection of the structured pseudofunctor composition constraint. -/
private theorem realization_mapComp'_hom_carrier
    {A B C : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (eq : f ≫ g = fg)
    (M : (unrankedStructuresPseudofunctor P).obj A) (s : sig.SortType) :
    (((unrankedStructuresPseudofunctor P).mapComp' f g fg eq).hom.toNatTrans.app M).hom.2.onSort s =
      ((quasiCoherentModulesPseudofunctor.mapComp' f g fg eq).hom.toNatTrans.app
        ((allSchemeCarrierFunctor P A.as.unop s).obj M)).hom := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  cases f
  cases g
  rfl

/-- Carrier projection of the inverse structured composition constraint. -/
private theorem realization_mapComp'_inv_carrier
    {A B C : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (eq : f ≫ g = fg)
    (M : (unrankedStructuresPseudofunctor P).obj A) (s : sig.SortType) :
    (((unrankedStructuresPseudofunctor P).mapComp' f g fg eq).inv.toNatTrans.app M).hom.2.onSort s =
      ((quasiCoherentModulesPseudofunctor.mapComp' f g fg eq).inv.toNatTrans.app
        ((allSchemeCarrierFunctor P A.as.unop s).obj M)).hom := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  cases f
  cases g
  rfl

/-- Carrier projection commutes with the actual overlap pullback of a map. -/
private theorem realization_pullHom_carrier
    {X₁ X₂ Y Y' : Scheme.{u}}
    {M : UnrankedRealization P X₁} {N : UnrankedRealization P X₂}
    {p : Y ⟶ X₁} {q : Y ⟶ X₂}
    (m : (unrankedPullback P p).obj M ⟶
      (unrankedPullback P q).obj N)
    (g : Y' ⟶ Y) (gp : Y' ⟶ X₁) (gq : Y' ⟶ X₂)
    (hp : g ≫ p = gp) (hq : g ≫ q = gq) (s : sig.SortType) :
    (pullHom (F := unrankedStructuresPseudofunctor P) m g gp gq hp hq).hom.2.onSort s =
      (pullHom (F := quasiCoherentModulesPseudofunctor)
        (M₁ := (allSchemeCarrierFunctor P X₁ s).obj M)
        (M₂ := (allSchemeCarrierFunctor P X₂ s).obj N)
        (f₁ := p) (f₂ := q) (ObjectProperty.homMk (m.hom.2.onSort s)) g gp gq hp hq).hom := by
  change
    (((unrankedStructuresPseudofunctor P).mapComp' p.op.toLoc g.op.toLoc gp.op.toLoc _).hom.toNatTrans.app M).hom.2.onSort s ≫
      (Scheme.Modules.pullback g).map (m.hom.2.onSort s) ≫
      (((unrankedStructuresPseudofunctor P).mapComp' q.op.toLoc g.op.toLoc gq.op.toLoc _).inv.toNatTrans.app N).hom.2.onSort s = _
  rw [realization_mapComp'_hom_carrier, realization_mapComp'_inv_carrier]
  rfl

/-- The actual carrier at one sort of structured descent data, including
all transition maps on the original overlap test objects. -/
def realizationCarrierDescentData {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (s : sig.SortType) :
    FppfModuleDescentData cover where
  obj i := (allSchemeCarrierFunctor P (cover.X i) s).obj (D.obj i)
  hom _ q _ _ p r hp hr := ObjectProperty.homMk ((D.hom q p r hp hr).hom.2.onSort s)
  pullHom_hom _ _ g q q' eq _ _ p r hp hr gp gr hgp hgr := by
    apply ObjectProperty.hom_ext
    rw [← realization_pullHom_carrier P _ g gp gr hgp hgr s]
    exact congrArg (fun m => m.hom.2.onSort s) (D.pullHom_hom g q q' eq p r hp hr gp gr hgp hgr)
  hom_self _ q _ p hp := ObjectProperty.hom_ext _
    (congrArg (fun m => m.hom.2.onSort s) (D.hom_self q p hp))
  hom_comp _ q _ _ _ p r t hp hr ht := ObjectProperty.hom_ext _
    (congrArg (fun m => m.hom.2.onSort s) (D.hom_comp q p r t hp hr ht))

/-- Carrier families for the operation descent theorem, indexed by the original cover. -/
private def realizationLocalCarriers {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (i : cover.I₀) :
    sig.SortType → (cover.X i).Modules :=
  (D.obj i).obj.2.carrier

/-- Read an overlap carrier map through the thin quasi-coherent datum,
so applying the operation descent API retains no primitive-structure parameters. -/
private def realizationTransitionCarrier {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) :
    ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (_hp : p ≫ cover.f i = q) (_hr : r ≫ cover.f j = q) (s : sig.SortType),
      (Scheme.Modules.pullback p).obj (realizationLocalCarriers P cover D i s) ⟶
        (Scheme.Modules.pullback r).obj (realizationLocalCarriers P cover D j s) :=
  fun {_Y} q {_i _j} p r hp hr s =>
    ((realizationCarrierDescentData P cover D s).hom q p r hp hr).hom

/-- Restrict global actual sheaf realizations to their fppf descent data. -/
abbrev fppfRealizationComparison {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :=
  (unrankedStructuresPseudofunctor P).toDescentData cover.f


/-- The canonical structured transition has the canonical module transition on each carrier. -/
private theorem realization_canonical_hom_carrier
    {X Y : Scheme.{u}} {I : Type v} {U : I → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    (A : UnrankedRealization P X) (q : Y ⟶ X) {i j : I}
    (p : Y ⟶ U i) (r : Y ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q)
    (s : sig.SortType) :
    ((((unrankedStructuresPseudofunctor P).toDescentData f).obj A).hom q p r hp hr).hom.2.onSort s =
      (((quasiCoherentModulesPseudofunctor.toDescentData f).obj
        ((allSchemeCarrierFunctor P X s).obj A)).hom q p r hp hr).hom := by
  change
    (((unrankedStructuresPseudofunctor P).mapComp' (f i).op.toLoc p.op.toLoc q.op.toLoc _).inv.toNatTrans.app A).hom.2.onSort s ≫
      (((unrankedStructuresPseudofunctor P).mapComp' (f j).op.toLoc r.op.toLoc q.op.toLoc _).hom.toNatTrans.app A).hom.2.onSort s = _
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
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : UnrankedRealization P X}
    (m : (fppfRealizationComparison P cover).obj A ⟶
      (fppfRealizationComparison P cover).obj B) (s : sig.SortType) :
    (fppfModuleComparison cover).obj ((allSchemeCarrierFunctor P X s).obj A) ⟶
      (fppfModuleComparison cover).obj ((allSchemeCarrierFunctor P X s).obj B) :=
  ((strongTransToDescentDataIso (schemeCarrierStrongTrans P s) cover.f).app A).inv ≫
    (strongTransDescentFunctor (schemeCarrierStrongTrans P s) cover.f).map m ≫
      ((strongTransToDescentDataIso (schemeCarrierStrongTrans P s) cover.f).app B).hom

/-- The carrier descent map retains every original local sheaf map. -/
private theorem realization_canonical_carrier_map_hom {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {A B : UnrankedRealization P X}
    (m : (fppfRealizationComparison P cover).obj A ⟶
      (fppfRealizationComparison P cover).obj B) (s : sig.SortType) (i : cover.I₀) :
    ((realization_canonical_carrier_map P cover m s).hom i).hom =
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
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : UnrankedRealization P X}
    (m : (fppfRealizationComparison P cover).obj A ⟶
      (fppfRealizationComparison P cover).obj B) (s : sig.SortType) :
    A.obj.2.carrier s ⟶ B.obj.2.carrier s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact ((fppfModuleComparison cover).preimage
    (realization_canonical_carrier_map P cover m s)).hom

/-- The recovered carrier map restricts to each original local map. -/
private theorem realization_descended_carrier_map_eq
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : UnrankedRealization P X}
    (m : (fppfRealizationComparison P cover).obj A ⟶
      (fppfRealizationComparison P cover).obj B) (s : sig.SortType) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).map (realization_descended_carrier_map P cover m s) =
      (m.hom i).hom.2.onSort s := by
  letI := fppfModuleComparison_isEquivalence cover
  have eq := congrArg (fun m => (m.hom i).hom)
    ((fppfModuleComparison cover).map_preimage (realization_canonical_carrier_map P cover m s))
  change ((quasiCoherentModulesPseudofunctor.map (cover.f i).op.toLoc).toFunctor.map
    ((fppfModuleComparison cover).preimage (realization_canonical_carrier_map P cover m s))).hom =
      ((realization_canonical_carrier_map P cover m s).hom i).hom at eq
  rw [quasiCoherent_pullback_map_hom, realization_canonical_carrier_map_hom] at eq
  exact eq

/-- Primitive operation preservation of the recovered carrier maps is reflected by the fppf cover. -/
private def realization_descended_structure_map
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : UnrankedRealization P X}
    (m : (fppfRealizationComparison P cover).obj A ⟶
      (fppfRealizationComparison P cover).obj B) : A.obj.2 ⟶ B.obj.2 where
  onSort := realization_descended_carrier_map P cover m
  preservesTotal op := by
    apply operation_preservation_of_fppf cover
      ((unrankedToQuasiCoherent P X).obj A).property
      ((unrankedToQuasiCoherent P X).obj B).property
    intro i
    simp only [realization_descended_carrier_map_eq]
    exact (m.hom i).hom.2.preservesTotal op
  preservesQuantity q := by
    apply operation_preservation_of_fppf cover
      ((unrankedToQuasiCoherent P X).obj A).property
      ((unrankedToQuasiCoherent P X).obj B).property
    intro i
    simp only [realization_descended_carrier_map_eq]
    exact (m.hom i).hom.2.preservesQuantity q

/-- Combine the descended primitive map with equality of the actual coefficient maps. -/
private def realization_descended_all_map
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {A B : UnrankedRealization P X}
    (m : (fppfRealizationComparison P cover).obj A ⟶
      (fppfRealizationComparison P cover).obj B) : A ⟶ B :=
  ObjectProperty.homMk
    (Discrete.eqToHom (fppfCover_hom_ext cover (fun i => Discrete.eq_of_hom (m.hom i).hom.1)),
      realization_descended_structure_map P cover m)

/-- The reconstructed global map recovers the original compatible local family. -/
private theorem realization_descended_all_map_map {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {A B : UnrankedRealization P X}
    (m : (fppfRealizationComparison P cover).obj A ⟶
      (fppfRealizationComparison P cover).obj B) :
    (fppfRealizationComparison P cover).map (realization_descended_all_map P cover m) = m := by
  apply DescentData.hom_ext
  intro i
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    exact realization_descended_carrier_map_eq P cover m s i

/-- Reconstructing the restrictions of a global map returns that map. -/
private theorem realization_descended_all_map_preimage {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) {A B : UnrankedRealization P X} (m : A ⟶ B) :
    realization_descended_all_map P cover ((fppfRealizationComparison P cover).map m) = m := by
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    apply quasiCoherentMap_eq_of_fppf cover
      ((A.property.1 s).quasiCoherent) ((B.property.1 s).quasiCoherent)
    intro i
    exact realization_descended_carrier_map_eq P cover _ s i

/-- The explicitly reconstructed structure maps prove fullness of the comparison. -/
private theorem realizationComparison_full {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P cover).Full where
  map_surjective m := ⟨realization_descended_all_map P cover m,
    realization_descended_all_map_map P cover m⟩

/-- Uniqueness of reconstructed carrier maps proves faithfulness of the comparison. -/
private theorem realizationComparison_faithful {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P cover).Faithful where
  map_injective {A B} {m n} h := by
    have eq := congrArg (realization_descended_all_map P cover) h
    exact (realization_descended_all_map_preimage P cover m).symm.trans
      (eq.trans (realization_descended_all_map_preimage P cover n))

/-- The actual structured comparison is fully faithful: each carrier map
descends through the module comparison and preservation is fppf local. -/
def fppfRealizationComparison_fullyFaithful {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P cover).FullyFaithful := by
  letI := realizationComparison_full P cover
  letI := realizationComparison_faithful P cover
  exact Functor.FullyFaithful.ofFullyFaithful (fppfRealizationComparison P cover)

/-- Choose the quasi-coherent module supplied by effective module descent. -/
private def realizationInverseCarrier {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (s : sig.SortType) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objPreimage (realizationCarrierDescentData P cover D s)

/-- Retain the actual module underlying the chosen global carrier. -/
private def realizationDescendedRawCarrier {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (s : sig.SortType) : X.Modules :=
  (realizationInverseCarrier P cover D s).obj

/-- The chosen descended carrier is quasi-coherent. -/
private theorem realizationDescendedRawCarrier_quasiCoherent {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) (s : sig.SortType) :
    IsQuasiCoherentModule (realizationDescendedRawCarrier P cover D s) :=
  (realizationInverseCarrier P cover D s).property

/-- The global carrier is displayed as its actual module and QC proof.
Implementation notes: this literal display keeps the canonical transition
formulas from expanding the chosen descent object during type checking. -/
abbrev realizationDescendedCarrier {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (s : sig.SortType) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) :=
  ⟨realizationDescendedRawCarrier P cover D s,
    realizationDescendedRawCarrier_quasiCoherent P cover D s⟩

/-- The literal module presentation identifies with the chosen QC object. -/
private def realizationDescendedCarrierToInverseIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) (s : sig.SortType) :
    (⟨realizationDescendedRawCarrier P cover D s,
      realizationDescendedRawCarrier_quasiCoherent P cover D s⟩ :
        quasiCoherentModulesPseudofunctor.obj (.mk (op X))) ≅
      realizationInverseCarrier P cover D s :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- Effective module descent identifies the chosen global carrier with its datum. -/
private def realizationInverseCarrierComparisonIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) (s : sig.SortType) :
    (fppfModuleComparison cover).obj (realizationInverseCarrier P cover D s) ≅
      realizationCarrierDescentData P cover D s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact (fppfModuleComparison cover).objObjPreimageIso (realizationCarrierDescentData P cover D s)

/-- The actual comparison counit has a literal QC object as its source.
The intervening comparison is the identity on the underlying module. -/
def realizationDescendedCarrierComparisonIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (s : sig.SortType) :
    (fppfModuleComparison cover).obj
      ⟨realizationDescendedRawCarrier P cover D s,
        realizationDescendedRawCarrier_quasiCoherent P cover D s⟩ ≅
      realizationCarrierDescentData P cover D s :=
  (fppfModuleComparison cover).mapIso (realizationDescendedCarrierToInverseIso P cover D s) ≪≫
    realizationInverseCarrierComparisonIso P cover D s

/-- The restriction of the descended carrier identifies with the original
local carrier, through the canonical comparison counit. -/
def realizationDescendedCarrierIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (i : cover.I₀) (s : sig.SortType) :
    (Scheme.Modules.pullback (cover.f i)).obj (realizationDescendedRawCarrier P cover D s) ≅
      (D.obj i).obj.2.carrier s := by
  exact (ObjectProperty.ι _).mapIso ((fppfModuleDescentEvaluation cover i).mapIso
    (realizationDescendedCarrierComparisonIso P cover D s))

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
    (D : FppfRealizationDescentData P cover) (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j) (hp : p ≫ cover.f i = q)
    (hr : r ≫ cover.f j = q) (s : sig.SortType) :
    (Scheme.Modules.pullback p).map (realizationDescendedCarrierIso P cover D i s).hom ≫
      realizationTransitionCarrier P cover D q p r hp hr s =
    canonicalModuleTransition cover (realizationDescendedRawCarrier P cover D s)
        (realizationDescendedRawCarrier_quasiCoherent P cover D s) q p r hp hr ≫
      (Scheme.Modules.pullback r).map (realizationDescendedCarrierIso P cover D j s).hom := by
  have h := moduleDescentMap_raw_comm cover
    (realizationDescendedCarrierComparisonIso P cover D s).hom q p r hp hr
  exact h.trans (congrArg (fun t => t ≫ (Scheme.Modules.pullback r).map
    (realizationDescendedCarrierIso P cover D j s).hom)
    (canonicalModuleTransition_asComparison cover (realizationDescendedRawCarrier P cover D s)
      (realizationDescendedRawCarrier_quasiCoherent P cover D s) q p r hp hr).symm)

/-- Each structured transition also identifies the two pulled-back coefficient maps. -/
private theorem realization_local_base_maps_compatible {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) :
    Presieve.Arrows.Compatible (yoneda.obj (Spec (CommRingCat.of k))) cover.f
      (fun i => (D.obj i).obj.1.as) := by
  intro i j Y p r w
  exact Discrete.eq_of_hom (D.hom (p ≫ cover.f i) p r rfl w.symm).hom.1

/-- The map of the descended realization to the coefficient scheme is
descended from the original local base maps, rather than selected anew. -/
def realizationDescendedBaseMap {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) : X ⟶ Spec (CommRingCat.of k) :=
  (fppfBaseMaps_existUnique cover (fun i => (D.obj i).obj.1.as)
    (realization_local_base_maps_compatible P cover D)).choose

/-- The descended coefficient map recovers every original local map. -/
theorem realizationDescendedBaseMap_recovers {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (i : cover.I₀) :
    cover.f i ≫ realizationDescendedBaseMap P cover D = (D.obj i).obj.1.as :=
  (fppfBaseMaps_existUnique cover (fun i => (D.obj i).obj.1.as)
    (realization_local_base_maps_compatible P cover D)).choose_spec.1 i


/-- Finite local freeness supplies the local carrier quasi-coherence. -/
private theorem realizationLocalCarrier_quasiCoherent {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover)
    (i : cover.I₀) : ∀ s, IsQuasiCoherentModule (realizationLocalCarriers P cover D i s) :=
  fun s => ((D.obj i).property.1 s).quasiCoherent

/-- Operation gluing applies to each original local primitive map of a structured datum. -/
private theorem realization_operation_exists {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover)
    (ss : List sig.SortType) (out : sig.SortType)
    (a : ∀ i, tensorModules (realizationLocalCarriers P cover D i) ss ⟶
      realizationLocalCarriers P cover D i out)
    (preserves : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (tensorModulesPullbackIso p (realizationLocalCarriers P cover D i)
        (realizationLocalCarrier_quasiCoherent P cover D i) ss).inv ≫
        (Scheme.Modules.pullback p).map (a i) ≫ realizationTransitionCarrier P cover D q p r hp hr out =
      tensorModulesMap (realizationTransitionCarrier P cover D q p r hp hr) ss ≫
        (tensorModulesPullbackIso r (realizationLocalCarriers P cover D j)
          (realizationLocalCarrier_quasiCoherent P cover D j) ss).inv ≫
          (Scheme.Modules.pullback r).map (a j)) :
    ∃ op : tensorModules (realizationDescendedRawCarrier P cover D) ss ⟶
      realizationDescendedRawCarrier P cover D out,
      ∀ i,
      ((tensorModulesPullbackIso (cover.f i)
          (realizationDescendedRawCarrier P cover D)
          (realizationDescendedRawCarrier_quasiCoherent P cover D) ss).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map op) ≫
          (realizationDescendedCarrierIso P cover D i out).hom =
        tensorModulesMap (fun s => (realizationDescendedCarrierIso P cover D i s).hom) ss ≫ a i :=
  exists_operation_of_fppf_carrier_isomorphisms cover
    (realizationDescendedRawCarrier P cover D)
    (realizationDescendedRawCarrier_quasiCoherent P cover D)
    (realizationLocalCarriers P cover D)
    (realizationLocalCarrier_quasiCoherent P cover D)
    (realizationDescendedCarrierIso P cover D) ss out a
    (realizationTransitionCarrier P cover D)
    (fun {_Y} q {_i _j} p r hp hr s =>
      realizationDescendedCarrierIso_comm P cover D q p r hp hr s)
    preserves

/-- Apply the operation descent API to a selected total-operation symbol. -/
private theorem realization_total_operation_exists {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) (op : sig.Total) :
    ∃ a : tensorModules (fun s => (realizationDescendedRawCarrier P cover D s))
        (sig.totalArity op).inputs ⟶ (realizationDescendedRawCarrier P cover D (sig.totalArity op).output),
      ∀ i,
        ((tensorModulesPullbackIso (cover.f i)
            (fun s => (realizationDescendedRawCarrier P cover D s))
            (fun s => (realizationDescendedRawCarrier_quasiCoherent P cover D s)) (sig.totalArity op).inputs).inv ≫
          (Scheme.Modules.pullback (cover.f i)).map a) ≫
            (realizationDescendedCarrierIso P cover D i (sig.totalArity op).output).hom =
          tensorModulesMap (fun s => (realizationDescendedCarrierIso P cover D i s).hom)
            (sig.totalArity op).inputs ≫ (D.obj i).obj.2.total op := by
  exact realization_operation_exists P cover D (sig.totalArity op).inputs
    (sig.totalArity op).output (fun i => (D.obj i).obj.2.total op) (by
      intro Y q i j p r hp hr
      exact (D.hom q p r hp hr).hom.2.preservesTotal op)

/-- Apply the operation descent API to a selected quantity symbol. -/
private theorem realization_quantity_operation_exists {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) (op : sig.Quantity) :
    ∃ a : tensorModules (fun s => (realizationDescendedRawCarrier P cover D s))
        (sig.quantityArity op).inputs ⟶ (realizationDescendedRawCarrier P cover D (sig.quantityArity op).output),
      ∀ i,
        ((tensorModulesPullbackIso (cover.f i)
            (fun s => (realizationDescendedRawCarrier P cover D s))
            (fun s => (realizationDescendedRawCarrier_quasiCoherent P cover D s)) (sig.quantityArity op).inputs).inv ≫
          (Scheme.Modules.pullback (cover.f i)).map a) ≫
            (realizationDescendedCarrierIso P cover D i (sig.quantityArity op).output).hom =
          tensorModulesMap (fun s => (realizationDescendedCarrierIso P cover D i s).hom)
            (sig.quantityArity op).inputs ≫ (D.obj i).obj.2.quantity op := by
  exact realization_operation_exists P cover D (sig.quantityArity op).inputs
    (sig.quantityArity op).output (fun i => (D.obj i).obj.2.quantity op) (by
      intro Y q i j p r hp hr
      exact (D.hom q p r hp hr).hom.2.preservesQuantity op)

/-- A selected descended total operation, with its literal tensor-source type. -/
private def descendedTotal {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (op : sig.Total) :
    tensorModules (realizationDescendedRawCarrier P cover D) (sig.totalArity op).inputs ⟶
      realizationDescendedRawCarrier P cover D (sig.totalArity op).output :=
  (realization_total_operation_exists P cover D op).choose

/-- A selected descended quantity operation, with its literal tensor-source type. -/
private def descendedQuantity {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (op : sig.Quantity) :
    tensorModules (realizationDescendedRawCarrier P cover D) (sig.quantityArity op).inputs ⟶
      realizationDescendedRawCarrier P cover D (sig.quantityArity op).output :=
  (realization_quantity_operation_exists P cover D op).choose

/-- Primitive sheaf operations are descended from the original local
operations through the fully faithful module comparison. -/
abbrev realizationDescendedStructure {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) : QuasiCoherentSchemeTensorStructure X sig :=
  ⟨{ carrier := realizationDescendedRawCarrier P cover D
     total := descendedTotal P cover D
     quantity := descendedQuantity P cover D },
    realizationDescendedRawCarrier_quasiCoherent P cover D⟩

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
    (D : FppfRealizationDescentData P cover) (i : cover.I₀) :
    (schemeStructurePullback (cover.f i) (realizationDescendedStructure P cover D)).obj ≅
      (D.obj i).obj.2 :=
  schemePullbackStructureIsoOfOperations (cover.f i)
    (fun s => (realizationDescendedRawCarrier P cover D s))
    (fun s => (realizationDescendedRawCarrier_quasiCoherent P cover D s))
    (fun op => (realization_total_operation_exists P cover D op).choose)
    (fun op => (realization_quantity_operation_exists P cover D op).choose)
    (D.obj i).obj.2 (realizationDescendedCarrierIso P cover D i)
    (fun op => (realization_total_operation_exists P cover D op).choose_spec i)
    (fun op => (realization_quantity_operation_exists P cover D op).choose_spec i)

/-- Finite local freeness and written Laws are reflected by the original
cover, allowing the rank to vary from one covering component to another. -/
private theorem realization_descended_property {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) :
    (∀ s, IsFiniteLocallyFreeModule ((realizationDescendedStructure P cover D).obj.carrier s)) ∧
      SatisfiesSchemeLaws P (realizationDescendedBaseMap P cover D)
        (realizationDescendedStructure P cover D).obj := by
  refine ⟨fun s => ?_, ?_⟩
  · let small : FppfCover.{u,u} X := {
      I₀ := X
      X x := cover.X (cover.idx x)
      f x := cover.f (cover.idx x)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun x => ⟨x, cover.covers x⟩, fun x => cover.map_prop (cover.idx x)⟩ }
    apply isFiniteLocallyFreeModule_of_fppfCover small
      ((realizationDescendedStructure P cover D).property s)
    intro x
    exact ((D.obj (cover.idx x)).property.1 s).ofIso
      (realizationDescendedCarrierIso P cover D (cover.idx x) s).symm
  · apply satisfiesSchemeLaws_of_fppf_cover P cover
      (realizationDescendedBaseMap P cover D) (realizationDescendedStructure P cover D)
    intro i
    rw [realizationDescendedBaseMap_recovers]
    exact (SatisfiesSchemeLaws.iff_of_iso P (D.obj i).obj.1.as
      (realizationDescendedStructureIso P cover D i)).mpr (D.obj i).property.2

/-- The descended realization retains the uniquely descended coefficient
map and the independently descended finite-rank sheaf structure. -/
def realizationDescendedObject {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) : UnrankedRealization P X :=
  ⟨(Discrete.mk (realizationDescendedBaseMap P cover D),
    (realizationDescendedStructure P cover D).obj),
    realization_descended_property P cover D⟩

/-- Recover the local primitive structure and the original coefficient map together. -/
def realizationDescendedObjectLocalIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (i : cover.I₀) :
    (unrankedPullback P (cover.f i)).obj (realizationDescendedObject P cover D) ≅
      D.obj i := by
  refine ObjectProperty.isoMk _ (Iso.prod
    (eqToIso (congrArg Discrete.mk (realizationDescendedBaseMap_recovers P cover D i)))
    (schemePullbackStructureIsoOfOperations (cover.f i)
      (fun s => (realizationDescendedRawCarrier P cover D s))
      ((unrankedToQuasiCoherent P X).obj (realizationDescendedObject P cover D)).property
      (fun op => (realization_total_operation_exists P cover D op).choose)
      (fun op => (realization_quantity_operation_exists P cover D op).choose)
      (D.obj i).obj.2 (realizationDescendedCarrierIso P cover D i) ?_ ?_))
  · intro op
    exact operation_preservation_change_qc_proof (cover.f i)
      (fun s => (realizationDescendedRawCarrier P cover D s))
      (fun s => (realizationDescendedRawCarrier_quasiCoherent P cover D s))
      ((unrankedToQuasiCoherent P X).obj (realizationDescendedObject P cover D)).property
      (D.obj i).obj.2.carrier (realizationDescendedCarrierIso P cover D i)
      (sig.totalArity op).inputs (sig.totalArity op).output _ _
      ((realization_total_operation_exists P cover D op).choose_spec i)
  · intro op
    exact operation_preservation_change_qc_proof (cover.f i)
      (fun s => (realizationDescendedRawCarrier P cover D s))
      (fun s => (realizationDescendedRawCarrier_quasiCoherent P cover D s))
      ((unrankedToQuasiCoherent P X).obj (realizationDescendedObject P cover D)).property
      (D.obj i).obj.2.carrier (realizationDescendedCarrierIso P cover D i)
      (sig.quantityArity op).inputs (sig.quantityArity op).output _ _
      ((realization_quantity_operation_exists P cover D op).choose_spec i)

/-- The recovering realization isomorphism retains the module comparison counit on each carrier. -/
private theorem realizationDescendedObjectLocalIso_onSort {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover)
    (i : cover.I₀) (s : sig.SortType) :
    (realizationDescendedObjectLocalIso P cover D i).hom.hom.2.onSort s =
      (realizationDescendedCarrierIso P cover D i s).hom := by
  rfl

/-- The carrier of the descended realization is the original descended module. -/
private def realizationDescendedObjectCarrierIso {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfRealizationDescentData P cover) (s : sig.SortType) :
    (allSchemeCarrierFunctor P X s).obj (realizationDescendedObject P cover D) ≅
      (⟨realizationDescendedRawCarrier P cover D s,
        realizationDescendedRawCarrier_quasiCoherent P cover D s⟩ :
          quasiCoherentModulesPseudofunctor.obj (.mk (op X))) :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- Compare the actual realization carrier with its original descent datum. -/
private def realizationDescendedObjectCarrierComparisonIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) (s : sig.SortType) :
    (fppfModuleComparison cover).obj
      ((allSchemeCarrierFunctor P X s).obj (realizationDescendedObject P cover D)) ≅
        realizationCarrierDescentData P cover D s :=
  (fppfModuleComparison cover).mapIso (realizationDescendedObjectCarrierIso P cover D s) ≪≫
    realizationDescendedCarrierComparisonIso P cover D s

/-- Restrict the realization carrier comparison to a covering component. -/
private def realizationDescendedObjectCarrierLocalIso {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover) (i : cover.I₀)
    (s : sig.SortType) :
    (Scheme.Modules.pullback (cover.f i)).obj (realizationDescendedRawCarrier P cover D s) ≅
      (D.obj i).obj.2.carrier s :=
  (ObjectProperty.ι _).mapIso ((fppfModuleDescentEvaluation cover i).mapIso
    (realizationDescendedObjectCarrierComparisonIso P cover D s))

/-- The realization comparison has the same underlying local carrier map. -/
private theorem realizationDescendedObjectCarrierLocalIso_hom {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover)
    (i : cover.I₀) (s : sig.SortType) :
    (realizationDescendedObjectCarrierLocalIso P cover D i s).hom =
      (realizationDescendedCarrierIso P cover D i s).hom := by
  change (Scheme.Modules.pullback (cover.f i)).map (𝟙 _) ≫
    (realizationDescendedCarrierIso P cover D i s).hom = _
  simp only [(Scheme.Modules.pullback (cover.f i)).map_id, Category.id_comp]

/-- The recovering isomorphisms respect every transition on the original overlap test objects. -/
private theorem realizationDescendedObjectLocalIso_comm {X Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfRealizationDescentData P cover)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (unrankedPullback P p).map (realizationDescendedObjectLocalIso P cover D i).hom ≫
        D.hom q p r hp hr =
      ((fppfRealizationComparison P cover).obj (realizationDescendedObject P cover D)).hom q p r hp hr ≫
        (unrankedPullback P r).map (realizationDescendedObjectLocalIso P cover D j).hom := by
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    change (Scheme.Modules.pullback p).map
        ((realizationDescendedObjectLocalIso P cover D i).hom.hom.2.onSort s) ≫
          (D.hom q p r hp hr).hom.2.onSort s =
      (((fppfRealizationComparison P cover).obj (realizationDescendedObject P cover D)).hom q p r hp hr).hom.2.onSort s ≫
        (Scheme.Modules.pullback r).map
          ((realizationDescendedObjectLocalIso P cover D j).hom.hom.2.onSort s)
    rw [realizationDescendedObjectLocalIso_onSort, realizationDescendedObjectLocalIso_onSort,
      realization_canonical_hom_carrier P cover.f (realizationDescendedObject P cover D) q p r hp hr s]
    have h := moduleDescentMap_raw_comm cover
      (realizationDescendedObjectCarrierComparisonIso P cover D s).hom q p r hp hr
    change (Scheme.Modules.pullback p).map
        (realizationDescendedObjectCarrierLocalIso P cover D i s).hom ≫
          (D.hom q p r hp hr).hom.2.onSort s =
      (((fppfModuleComparison cover).obj
        ((allSchemeCarrierFunctor P X s).obj (realizationDescendedObject P cover D))).hom q p r hp hr).hom ≫
        (Scheme.Modules.pullback r).map (realizationDescendedObjectCarrierLocalIso P cover D j s).hom at h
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
    (D : FppfRealizationDescentData P cover) :
    (fppfRealizationComparison P cover).obj (realizationDescendedObject P cover D) ≅ D :=
  descentIsoOfExplicitComm (realizationDescendedObjectLocalIso P cover D)
    (realizationDescendedObjectLocalIso_comm P cover D)

/-- Effectivity of objects follows from module descent for carriers and
primitive maps, reflection of rank and Laws, and descent of the base map. -/
theorem fppfRealizationComparison_essSurj {X : Scheme.{u}} (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P cover).EssSurj where
  mem_essImage D := ⟨realizationDescendedObject P cover D,
    ⟨realizationDescendedComparisonIso P cover D⟩⟩

/-- Effective descent in Lemma 6.2 for objects and all compatible maps,
for every fppf family of every scheme, at an arbitrary index universe. -/
theorem fppfRealizationComparison_isEquivalence {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) :
    (fppfRealizationComparison P cover).IsEquivalence := by
  let ff := fppfRealizationComparison_fullyFaithful P cover
  exact ⟨ff.faithful, ff.full, fppfRealizationComparison_essSurj P cover⟩

/-- The original comparison on a Zariski open cover in Lemma 6.2 is an
equivalence, retaining all maps and the actual overlap pullbacks. -/
theorem zariskiRealizationComparison_isEquivalence {X : Scheme.{u}}
    (cover : Scheme.OpenCover.{v} X) :
    ((unrankedStructuresPseudofunctor P).toDescentData cover.f).IsEquivalence := by
  let fppf : FppfCover.{u,v} X := cover.changeProp (fun i => by
    letI : IsOpenImmersion (cover.f i) := cover.map_prop i
    exact ⟨inferInstanceAs (Flat (cover.f i)),
      inferInstanceAs (LocallyOfFinitePresentation (cover.f i))⟩)
  exact fppfRealizationComparison_isEquivalence P fppf


end
end SHIGURE.RealizationFamilies.Quotient.RankGluing
