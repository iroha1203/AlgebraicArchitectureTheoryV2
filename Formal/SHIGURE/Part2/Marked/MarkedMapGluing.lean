import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence
import Formal.SHIGURE.Part2.Schemes.Effective.FppfStack
import Formal.SHIGURE.Part2.Schemes.AffineModuleEpimorphisms

/-! # Gluing maps of surjectively marked realizations

The separatedness and map gluing used by Theorem 6.5 come from actual
quasi-coherent module descent. Compatibility of local marked maps is a
consequence of the surjectivity of the named markings.
-/

universe u v

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent

noncomputable section

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable {X Y Z : Scheme.{u}}

/-- The actual quasi-coherent carrier of a marked object, used for module descent. -/
private def markedCarrier {b : X ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (s : sig.SortType) :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) :=
  ⟨A.obj.realization.obj.carrier s, (A.obj.realization.property.1 s).1.quasiCoherent⟩

/-- Canonical marked composition with an explicitly identified composite.
This API transports only the equality of the coefficient base map. -/
private def markedComposeIso (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (h : g ≫ f = q) (b : X ⟶ Spec (CommRingCat.of k))
    (A : SchemeMarkedRealization P generators rank b) :
    (schemeMarkedBaseCongr P generators rank
      (show g ≫ (f ≫ b) = q ≫ b by rw [← Category.assoc, h])).functor.obj
        ((schemeMarkedPullback P generators rank g (f ≫ b)).obj
          ((schemeMarkedPullback P generators rank f b).obj A)) ≅
      (schemeMarkedPullback P generators rank q b).obj A := by
  subst q
  exact (schemeMarkedPullbackComp P generators rank f g b).app A

/-- Carrier comparison for an identified composite is the actual module
pseudofunctor comparison, without an independent normalization. -/
private theorem markedComposeIso_hom (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (h : g ≫ f = q) (b : X ⟶ Spec (CommRingCat.of k))
    (A : SchemeMarkedRealization P generators rank b) (s : sig.SortType) :
    (markedComposeIso P generators rank f g q h b A).hom.hom.realization.hom.onSort s =
      ((quasiCoherentModulesPseudofunctor.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
        (congrArg (fun t => t.op.toLoc) h)).inv.toNatTrans.app
          (markedCarrier P generators rank A s)).hom := by
  subst q
  simp only [op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  rfl

/-- Inverse carrier comparison for an identified composite. -/
private theorem markedComposeIso_inv (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (h : g ≫ f = q) (b : X ⟶ Spec (CommRingCat.of k))
    (A : SchemeMarkedRealization P generators rank b) (s : sig.SortType) :
    (markedComposeIso P generators rank f g q h b A).inv.hom.realization.hom.onSort s =
      ((quasiCoherentModulesPseudofunctor.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
        (congrArg (fun t => t.op.toLoc) h)).hom.toNatTrans.app
          (markedCarrier P generators rank A s)).hom := by
  subst q
  simp only [op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  rfl

/-- An abstract category calculation converts equality of the two maps
transported to the common target into transition compatibility. -/
private theorem conjugated_compatibility {C : Type*} [Category* C]
    {Ai Aj A Bi Bj B : C} (a : A ≅ Ai) (a' : A ≅ Aj)
    (b : B ≅ Bi) (b' : B ≅ Bj) (m : Ai ⟶ Bi) (n : Aj ⟶ Bj)
    (h : a.hom ≫ m ≫ b.inv = a'.hom ≫ n ≫ b'.inv) :
    m ≫ (b.inv ≫ b'.hom) = (a.inv ≫ a'.hom) ≫ n := by
  apply (cancel_epi a.hom).mp
  apply (cancel_mono b'.inv).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h

/-- Transport a local marked map to the pullback along its identified
composite, using only canonical comparisons of the actual pullbacks. -/
private def markedTransferredMap (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (h : g ≫ f = q) (b : X ⟶ Spec (CommRingCat.of k))
    (A B : SchemeMarkedRealization P generators rank b)
    (m : (schemeMarkedPullback P generators rank f b).obj A ⟶
      (schemeMarkedPullback P generators rank f b).obj B) :
    (schemeMarkedPullback P generators rank q b).obj A ⟶
      (schemeMarkedPullback P generators rank q b).obj B :=
  (markedComposeIso P generators rank f g q h b A).inv ≫
    (schemeMarkedBaseCongr P generators rank
      (show g ≫ (f ≫ b) = q ≫ b by rw [← Category.assoc, h])).functor.map
      ((schemeMarkedPullback P generators rank g (f ≫ b)).map m) ≫
    (markedComposeIso P generators rank f g q h b B).hom

/-- Carrier formula for a transported local map. -/
private theorem markedTransferredMap_onSort (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (h : g ≫ f = q) (b : X ⟶ Spec (CommRingCat.of k))
    (A B : SchemeMarkedRealization P generators rank b)
    (m : (schemeMarkedPullback P generators rank f b).obj A ⟶
      (schemeMarkedPullback P generators rank f b).obj B) (s : sig.SortType) :
    (markedTransferredMap P generators rank f g q h b A B m).hom.realization.hom.onSort s =
    (markedComposeIso P generators rank f g q h b A).inv.hom.realization.hom.onSort s ≫
      (Scheme.Modules.pullback g).map (m.hom.realization.hom.onSort s) ≫
      (markedComposeIso P generators rank f g q h b B).hom.hom.realization.hom.onSort s := rfl

/-- Abstract descent-transition calculation. Its proof is performed before
specializing the pseudofunctor or the carrier category. -/
private theorem canonicalMap_compatibility
    {C : Type*} [Category* C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {S T : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ S)
    (M N : F.obj (.mk (op S))) (q : T ⟶ S) {i j : I}
    (p : T ⟶ U i) (r : T ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q)
    {D : Type*} [Category* D] (G : F.obj (.mk (op T)) ⥤ D)
    (mi : G.obj ((F.map p.op.toLoc).toFunctor.obj ((F.map (f i).op.toLoc).toFunctor.obj M)) ⟶
      G.obj ((F.map p.op.toLoc).toFunctor.obj ((F.map (f i).op.toLoc).toFunctor.obj N)))
    (mj : G.obj ((F.map r.op.toLoc).toFunctor.obj ((F.map (f j).op.toLoc).toFunctor.obj M)) ⟶
      G.obj ((F.map r.op.toLoc).toFunctor.obj ((F.map (f j).op.toLoc).toFunctor.obj N)))
    (raw :
      G.map ((F.mapComp' (f i).op.toLoc p.op.toLoc q.op.toLoc
        (congrArg (fun t => t.op.toLoc) hp)).hom.toNatTrans.app M) ≫ mi ≫
      G.map ((F.mapComp' (f i).op.toLoc p.op.toLoc q.op.toLoc
        (congrArg (fun t => t.op.toLoc) hp)).inv.toNatTrans.app N) =
      G.map ((F.mapComp' (f j).op.toLoc r.op.toLoc q.op.toLoc
        (congrArg (fun t => t.op.toLoc) hr)).hom.toNatTrans.app M) ≫ mj ≫
      G.map ((F.mapComp' (f j).op.toLoc r.op.toLoc q.op.toLoc
        (congrArg (fun t => t.op.toLoc) hr)).inv.toNatTrans.app N)) :
    mi ≫ G.map (((F.toDescentData f).obj N).hom q p r hp hr) =
      G.map (((F.toDescentData f).obj M).hom q p r hp hr) ≫ mj := by
  let a := G.mapIso ((Cat.Hom.toNatIso (F.mapComp'
    (f i).op.toLoc p.op.toLoc q.op.toLoc (congrArg (fun t => t.op.toLoc) hp))).app M)
  let aj := G.mapIso ((Cat.Hom.toNatIso (F.mapComp'
    (f j).op.toLoc r.op.toLoc q.op.toLoc (congrArg (fun t => t.op.toLoc) hr))).app M)
  let b := G.mapIso ((Cat.Hom.toNatIso (F.mapComp'
    (f i).op.toLoc p.op.toLoc q.op.toLoc (congrArg (fun t => t.op.toLoc) hp))).app N)
  let bj := G.mapIso ((Cat.Hom.toNatIso (F.mapComp'
    (f j).op.toLoc r.op.toLoc q.op.toLoc (congrArg (fun t => t.op.toLoc) hr))).app N)
  have result := conjugated_compatibility a aj b bj mi mj raw
  change mi ≫ G.map (_ ≫ _) = G.map (_ ≫ _) ≫ mj
  rw [Functor.map_comp, Functor.map_comp]
  exact result

/-- Equality of pulled-back marked maps follows from the original
surjective markings, independently of any descent compatibility input. -/
private theorem marked_local_maps_compatible
    {I : Type v} {U : I → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    (b : X ⟶ Spec (CommRingCat.of k))
    (A B : SchemeMarkedRealization P generators rank b)
    (m : ∀ i, (schemeMarkedPullback P generators rank (f i) b).obj A ⟶
      (schemeMarkedPullback P generators rank (f i) b).obj B)
    {T : Scheme.{u}} (q : T ⟶ X) {i j : I} (p : T ⟶ U i) (r : T ⟶ U j)
    (hp : p ≫ f i = q) (hr : r ≫ f j = q) (s : sig.SortType) :
    (Scheme.Modules.pullback p).map ((m i).hom.realization.hom.onSort s) ≫
      (((quasiCoherentModulesPseudofunctor.toDescentData f).obj
        (markedCarrier P generators rank B s)).hom q p r hp hr).hom =
    (((quasiCoherentModulesPseudofunctor.toDescentData f).obj
        (markedCarrier P generators rank A s)).hom q p r hp hr).hom ≫
      (Scheme.Modules.pullback r).map ((m j).hom.realization.hom.onSort s) := by
  have eq := (schemeMarked_hom_subsingleton P generators rank _ _).elim
    (markedTransferredMap P generators rank (f i) p q hp b A B (m i))
    (markedTransferredMap P generators rank (f j) r q hr b A B (m j))
  have raw := congrArg (fun a => a.hom.realization.hom.onSort s) eq
  dsimp only [] at raw
  rw [markedTransferredMap_onSort, markedTransferredMap_onSort] at raw
  rw [markedComposeIso_inv, markedComposeIso_inv, markedComposeIso_hom, markedComposeIso_hom] at raw
  exact canonicalMap_compatibility quasiCoherentModulesPseudofunctor f _ _ q p r hp hr
    (ObjectProperty.ι (fun M : T.Modules => IsQuasiCoherentModule M)) _ _ raw

/-- Actual carrier map of quasi-coherent pullback. -/
private theorem quasiCoherentPullback_map_hom (f : Y ⟶ X)
    {M N : quasiCoherentModulesPseudofunctor.obj (.mk (op X))} (m : M ⟶ N) :
    ((quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor.map m).hom =
      (Scheme.Modules.pullback f).map m.hom := rfl

/-- Lift one compatibility square from underlying module maps to the
full quasi-coherent subcategory. -/
private theorem moduleDescentComm (cover : FppfCover.{u,v} X)
    (M N : quasiCoherentModulesPseudofunctor.obj (.mk (op X)))
    {T : Scheme.{u}} (q : T ⟶ X) {i j : cover.I₀}
    (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q)
    (mi : (Scheme.Modules.pullback (cover.f i)).obj M.obj ⟶ (Scheme.Modules.pullback (cover.f i)).obj N.obj)
    (mj : (Scheme.Modules.pullback (cover.f j)).obj M.obj ⟶ (Scheme.Modules.pullback (cover.f j)).obj N.obj)
    (compat : (Scheme.Modules.pullback p).map mi ≫
      (((fppfModuleComparison cover).obj N).hom q p r hp hr).hom =
      (((fppfModuleComparison cover).obj M).hom q p r hp hr).hom ≫
        (Scheme.Modules.pullback r).map mj) :
    (quasiCoherentModulesPseudofunctor.map p.op.toLoc).toFunctor.map
      (ObjectProperty.homMk mi :
        (quasiCoherentModulesPseudofunctor.map (cover.f i).op.toLoc).toFunctor.obj M ⟶
          (quasiCoherentModulesPseudofunctor.map (cover.f i).op.toLoc).toFunctor.obj N) ≫
      ((fppfModuleComparison cover).obj N).hom q p r hp hr =
      ((fppfModuleComparison cover).obj M).hom q p r hp hr ≫
        (quasiCoherentModulesPseudofunctor.map r.op.toLoc).toFunctor.map (ObjectProperty.homMk mj :
          (quasiCoherentModulesPseudofunctor.map (cover.f j).op.toLoc).toFunctor.obj M ⟶
            (quasiCoherentModulesPseudofunctor.map (cover.f j).op.toLoc).toFunctor.obj N) := by
  apply ObjectProperty.hom_ext
  rw [@ObjectProperty.FullSubcategory.comp_hom T.Modules _ (fun M => IsQuasiCoherentModule M),
    @ObjectProperty.FullSubcategory.comp_hom T.Modules _ (fun M => IsQuasiCoherentModule M),
    quasiCoherentPullback_map_hom, quasiCoherentPullback_map_hom,
    ObjectProperty.homMk_hom, ObjectProperty.homMk_hom]
  exact compat

/-- Generic constructor with the canonical local pullbacks exposed in its
arguments; this avoids reducing a concrete descent record during elaboration. -/
private def canonicalDescentMap
    {C : Type*} [Category* C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {S : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ S)
    (M N : F.obj (.mk (op S)))
    (m : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ⟶
      (F.map (f i).op.toLoc).toFunctor.obj N)
    (comm : ∀ {T : C} (q : T ⟶ S) {i j : I} (p : T ⟶ U i) (r : T ⟶ U j)
      (hp : p ≫ f i = q) (hr : r ≫ f j = q),
      (F.map p.op.toLoc).toFunctor.map (m i) ≫ ((F.toDescentData f).obj N).hom q p r hp hr =
        ((F.toDescentData f).obj M).hom q p r hp hr ≫ (F.map r.op.toLoc).toFunctor.map (m j)) :
    (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj N where
  hom := m
  comm _ q _ _ p r hp hr := comm q p r hp hr

/-- Abstract quasi-coherent constructor: underlying compatible module maps
form a morphism of the canonical descent data. -/
private def moduleDescentMap (cover : FppfCover.{u,v} X)
    (M N : quasiCoherentModulesPseudofunctor.obj (.mk (op X)))
    (m : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj M.obj ⟶
      (Scheme.Modules.pullback (cover.f i)).obj N.obj)
    (compat : ∀ {T : Scheme.{u}} (q : T ⟶ X) {i j : cover.I₀}
      (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (m i) ≫
        (((fppfModuleComparison cover).obj N).hom q p r hp hr).hom =
        (((fppfModuleComparison cover).obj M).hom q p r hp hr).hom ≫
          (Scheme.Modules.pullback r).map (m j)) :
    (fppfModuleComparison cover).obj M ⟶ (fppfModuleComparison cover).obj N :=
  canonicalDescentMap quasiCoherentModulesPseudofunctor cover.f M N
    (fun i => ObjectProperty.homMk (m i))
    (fun {_} q {_ _} p r hp hr => moduleDescentComm cover M N q p r hp hr _ _ (compat q p r hp hr))


/-- Local marked arrows automatically supply compatible module descent maps. -/
private def markedCarrierDescentMap {b : X ⟶ Spec (CommRingCat.of k)}
    (cover : FppfCover.{u,v} X) (A B : SchemeMarkedRealization P generators rank b)
    (m : ∀ i, (schemeMarkedPullback P generators rank (cover.f i) b).obj A ⟶
      (schemeMarkedPullback P generators rank (cover.f i) b).obj B) (s : sig.SortType) :
    (fppfModuleComparison cover).obj (markedCarrier P generators rank A s) ⟶
      (fppfModuleComparison cover).obj (markedCarrier P generators rank B s) :=
  moduleDescentMap cover (markedCarrier P generators rank A s) (markedCarrier P generators rank B s)
    (fun i => (m i).hom.realization.hom.onSort s)
    (fun {_} q {_ _} p r hp hr => marked_local_maps_compatible P generators rank cover.f b A B m q p r hp hr s)

/-- The global module map reconstructed by the proved module comparison. -/
private def markedGluedCarrier {b : X ⟶ Spec (CommRingCat.of k)}
    (cover : FppfCover.{u,v} X) (A B : SchemeMarkedRealization P generators rank b)
    (m : ∀ i, (schemeMarkedPullback P generators rank (cover.f i) b).obj A ⟶
      (schemeMarkedPullback P generators rank (cover.f i) b).obj B) (s : sig.SortType) :
    A.obj.realization.obj.carrier s ⟶ B.obj.realization.obj.carrier s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact ((fppfModuleComparison cover).preimage
    (markedCarrierDescentMap P generators rank cover A B m s)).hom

/-- The reconstructed module map restricts to the originally supplied local map. -/
private theorem markedGluedCarrier_eq {b : X ⟶ Spec (CommRingCat.of k)}
    (cover : FppfCover.{u,v} X) (A B : SchemeMarkedRealization P generators rank b)
    (m : ∀ i, (schemeMarkedPullback P generators rank (cover.f i) b).obj A ⟶
      (schemeMarkedPullback P generators rank (cover.f i) b).obj B) (s : sig.SortType)
    (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).map
      (markedGluedCarrier P generators rank cover A B m s) =
        (m i).hom.realization.hom.onSort s := by
  letI := fppfModuleComparison_isEquivalence cover
  exact congrArg (fun m => (m.hom i).hom)
    ((fppfModuleComparison cover).map_preimage
      (markedCarrierDescentMap P generators rank cover A B m s))

/-- Faithfulness of module descent detects equality of quasi-coherent sheaf maps. -/
private theorem moduleMap_eq_of_fppf (cover : FppfCover.{u,v} X)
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

/-- Primitive preservation is local because both finite tensor sources
and carrier targets are quasi-coherent. -/
private theorem markedOperation_preservation_of_fppf (cover : FppfCover.{u,v} X)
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
  apply moduleMap_eq_of_fppf cover (tensorModules_isQuasiCoherent E hE ss) (hF out)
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

/-- The reconstructed global carrier maps preserve all written primitive operations. -/
private def markedGluedStructure {b : X ⟶ Spec (CommRingCat.of k)}
    (cover : FppfCover.{u,v} X) (A B : SchemeMarkedRealization P generators rank b)
    (m : ∀ i, (schemeMarkedPullback P generators rank (cover.f i) b).obj A ⟶
      (schemeMarkedPullback P generators rank (cover.f i) b).obj B) :
    A.obj.realization.obj ⟶ B.obj.realization.obj where
  onSort := markedGluedCarrier P generators rank cover A B m
  preservesTotal op := by
    apply markedOperation_preservation_of_fppf cover
      (fun s => (A.obj.realization.property.1 s).1.quasiCoherent)
      (fun s => (B.obj.realization.property.1 s).1.quasiCoherent)
    intro i
    simp only [markedGluedCarrier_eq]
    exact (m i).hom.realization.hom.preservesTotal op
  preservesQuantity q := by
    apply markedOperation_preservation_of_fppf cover
      (fun s => (A.obj.realization.property.1 s).1.quasiCoherent)
      (fun s => (B.obj.realization.property.1 s).1.quasiCoherent)
    intro i
    simp only [markedGluedCarrier_eq]
    exact (m i).hom.realization.hom.preservesQuantity q

/-- Actual global marked maps exist from local marked maps on any fppf
cover. Compatibility is proved from marking rigidity inside the construction. -/
def schemeMarkedHom_glue_fppf {b : X ⟶ Spec (CommRingCat.of k)}
    (cover : FppfCover.{u,v} X) (A B : SchemeMarkedRealization P generators rank b)
    (m : ∀ i, (schemeMarkedPullback P generators rank (cover.f i) b).obj A ⟶
      (schemeMarkedPullback P generators rank (cover.f i) b).obj B) : A ⟶ B := by
  refine ObjectProperty.homMk
    { realization := ObjectProperty.homMk (markedGluedStructure P generators rank cover A B m)
      preserves := fun s => ?_ }
  apply moduleMap_eq_of_fppf cover (freeModuleSheaf_quasiCoherent X (generators s))
    (B.obj.realization.property.1 s).1.quasiCoherent
  intro i
  rw [Functor.map_comp]
  change (Scheme.Modules.pullback (cover.f i)).map (A.obj.marking s) ≫
    (Scheme.Modules.pullback (cover.f i)).map
      (markedGluedCarrier P generators rank cover A B m s) = _
  rw [markedGluedCarrier_eq]
  apply (cancel_epi (SchemeDescent.freeModuleSheafPullbackIso (cover.f i) (generators s)).inv).mp
  simpa only [Category.assoc] using (m i).hom.preserves s

/-- Every original local arrow is recovered; marked-map uniqueness makes
the restriction equation independent of choices in the module comparison. -/
theorem schemeMarkedHom_glue_fppf_restrict {b : X ⟶ Spec (CommRingCat.of k)}
    (cover : FppfCover.{u,v} X) (A B : SchemeMarkedRealization P generators rank b)
    (m : ∀ i, (schemeMarkedPullback P generators rank (cover.f i) b).obj A ⟶
      (schemeMarkedPullback P generators rank (cover.f i) b).obj B) (i : cover.I₀) :
    (schemeMarkedPullback P generators rank (cover.f i) b).map
      (schemeMarkedHom_glue_fppf P generators rank cover A B m) = m i :=
  (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _

/-- Local isomorphisms glue by descending their actual forward and inverse
marked maps; rigidity proves both inverse identities. -/
def schemeMarkedIso_glue_fppf {b : X ⟶ Spec (CommRingCat.of k)}
    (cover : FppfCover.{u,v} X) (A B : SchemeMarkedRealization P generators rank b)
    (e : ∀ i, (schemeMarkedPullback P generators rank (cover.f i) b).obj A ≅
      (schemeMarkedPullback P generators rank (cover.f i) b).obj B) : A ≅ B where
  hom := schemeMarkedHom_glue_fppf P generators rank cover A B (fun i => (e i).hom)
  inv := schemeMarkedHom_glue_fppf P generators rank cover B A (fun i => (e i).inv)
  hom_inv_id := (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _
  inv_hom_id := (schemeMarked_hom_subsingleton P generators rank _ _).elim _ _

/-- The open-cover instance of actual marked-map gluing, preserving the
original cover indices and every original pullback. -/
def schemeMarkedHom_glue_openCover {b : X ⟶ Spec (CommRingCat.of k)}
    (cover : Scheme.OpenCover.{v} X) (A B : SchemeMarkedRealization P generators rank b)
    (m : ∀ i, (schemeMarkedPullback P generators rank (cover.f i) b).obj A ⟶
      (schemeMarkedPullback P generators rank (cover.f i) b).obj B) : A ⟶ B :=
  schemeMarkedHom_glue_fppf P generators rank (effectiveOpenCoverAsFppf cover) A B m

/-- Actual marked isomorphisms glue on arbitrary scheme open covers.
The only local input is the family of isomorphisms. -/
def schemeMarkedIso_glue_openCover {b : X ⟶ Spec (CommRingCat.of k)}
    (cover : Scheme.OpenCover.{v} X) (A B : SchemeMarkedRealization P generators rank b)
    (e : ∀ i, (schemeMarkedPullback P generators rank (cover.f i) b).obj A ≅
      (schemeMarkedPullback P generators rank (cover.f i) b).obj B) : A ≅ B :=
  schemeMarkedIso_glue_fppf P generators rank (effectiveOpenCoverAsFppf cover) A B e

end
end SHIGURE.RealizationFamilies.Marked
