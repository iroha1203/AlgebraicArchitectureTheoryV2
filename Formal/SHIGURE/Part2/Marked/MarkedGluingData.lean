import Formal.SHIGURE.Part2.Marked.MarkedObjectDescent

/-! # Genuine marked overlap data and native descent

Local marked objects and original marked isomorphisms on common test
schemes determine native structured descent and a compatible morphism
from the actual named finite free source. Surjective markings force the
identity, cocycle and pullback compatibilities of the original maps.
-/

universe u v
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- The original composite structure map, identified with a common
covering test map solely by its written equality. -/
theorem markedCommonBase {X U T : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k))
    (f : U ⟶ X) (q : T ⟶ X) (p : T ⟶ U) (hp : p ≫ f = q) :
    p ≫ (f ≫ b) = q ≫ b :=
  (Category.assoc p f b).symm.trans (congrArg (fun h => h ≫ b) hp)

/-- Restrict an original local marked object to a common test scheme,
retaining its named free marking and every primitive operation. -/
def markedCommonPullback {X U T : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k))
    (f : U ⟶ X) (A : SchemeMarkedRealization P generators rank (f ≫ b))
    (q : T ⟶ X) (p : T ⟶ U) (hp : p ≫ f = q) :
    SchemeMarkedRealization P generators rank (q ≫ b) :=
  (schemeMarkedBaseCongrFunctor P generators rank (markedCommonBase b f q p hp)).obj
    ((schemeMarkedPullback P generators rank p (f ≫ b)).obj A)

/-- The actual marking-preserving comparison for restricting a common
test once more. Only canonical actual pullback composition is used. -/
def markedCommonPullbackIso {X U T Z : Scheme.{u}}
    (b : X ⟶ Spec (CommRingCat.of k)) (f : U ⟶ X)
    (A : SchemeMarkedRealization P generators rank (f ≫ b))
    (q : T ⟶ X) (p : T ⟶ U) (hp : p ≫ f = q)
    (g : Z ⟶ T) (q' : Z ⟶ X) (hq : g ≫ q = q')
    (gp : Z ⟶ U) (hgp : g ≫ p = gp) (hp' : gp ≫ f = q') :
    (schemeMarkedBaseCongrFunctor P generators rank (markedCommonBase b q q' g hq)).obj
      ((schemeMarkedPullback P generators rank g (q ≫ b)).obj
        (markedCommonPullback P generators rank b f A q p hp)) ≅
      markedCommonPullback P generators rank b f A q' gp hp' := by
  subst gp
  subst q'
  let comparison := (schemeMarkedPullbackComp P generators rank p g (f ≫ b)).app A
  let e := ((ObjectProperty.ι (fun C : SchemeTensorStructure Z sig =>
      ∀ s, IsQuasiCoherentModule (C.carrier s))).mapIso
    ((schemeStructurePullbackComp p g).app
      ((schemeRealizationToQuasiCoherent P rank (f ≫ b)).obj A.obj.realization)))
  apply schemeMarkedIsoMk P generators rank _ _ e
  intro s
  exact comparison.hom.hom.preserves s

/-- Local marked objects with original isomorphisms on every actual
common test. Marking rigidity will prove all descent compatibilities. -/
structure MarkedLocalGluingData {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (b : X ⟶ Spec (CommRingCat.of k)) where
  obj (i : cover.I₀) : SchemeMarkedRealization P generators rank (cover.f i ≫ b)
  iso {T : Scheme.{u}} (q : T ⟶ X) {i j : cover.I₀}
    (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    markedCommonPullback P generators rank b (cover.f i) (obj i) q p hp ≅
      markedCommonPullback P generators rank b (cover.f j) (obj j) q r hr

/-- The local actual marked object, forgetting only its marking. -/
def markedNativeObject {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b) (i : cover.I₀) :
    allSchemeRealizations P rank (cover.X i) :=
  ⟨(Discrete.mk (cover.f i ≫ b), (D.obj i).obj.realization.obj), (D.obj i).obj.realization.property⟩

/-- The original overlap isomorphism as an actual native structured arrow,
including equality of its actual coefficient structure maps. -/
def markedNativeHom {X T : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b)
    (q : T ⟶ X) {i j : cover.I₀} (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (allSchemeRealizationPullback P rank p).obj (markedNativeObject P generators rank D i) ⟶
      (allSchemeRealizationPullback P rank r).obj (markedNativeObject P generators rank D j) :=
  ObjectProperty.homMk
    (Discrete.eqToHom ((markedCommonBase b (cover.f i) q p hp).trans
      (markedCommonBase b (cover.f j) q r hr).symm),
      (D.iso q p r hp hr).hom.hom.realization.hom)

/-- The overlap identity is forced by the original surjective marking. -/
theorem markedNativeHom_self {X T : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b)
    (q : T ⟶ X) {i : cover.I₀} (p : T ⟶ cover.X i) (hp : p ≫ cover.f i = q) :
    markedNativeHom P generators rank D q p p hp hp = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact congrArg (fun m => m.hom.realization.hom)
      ((schemeMarked_hom_subsingleton P generators rank _ _).elim
        (D.iso q p p hp hp).hom (𝟙 _))

/-- The original marking forces the actual structured cocycle. -/
theorem markedNativeHom_comp {X T : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b)
    (q : T ⟶ X) {i j l : cover.I₀}
    (p : T ⟶ cover.X i) (r : T ⟶ cover.X j) (t : T ⟶ cover.X l)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (ht : t ≫ cover.f l = q) :
    markedNativeHom P generators rank D q p r hp hr ≫
      markedNativeHom P generators rank D q r t hr ht =
        markedNativeHom P generators rank D q p t hp ht := by
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact congrArg (fun m => m.hom.realization.hom)
      ((schemeMarked_hom_subsingleton P generators rank _ _).elim
        ((D.iso q p r hp hr).hom ≫ (D.iso q r t hr ht).hom) (D.iso q p t hp ht).hom)

/-- Canonical actual pullback composition transports an original marked
overlap map to the same original marked map on the new common test. -/
theorem markedNativeHom_pull {X T Z : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b)
    (g : Z ⟶ T) (q : T ⟶ X) (q' : Z ⟶ X) (hq : g ≫ q = q')
    {i j : cover.I₀} (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q)
    (gp : Z ⟶ cover.X i) (gr : Z ⟶ cover.X j)
    (hgp : g ≫ p = gp) (hgr : g ≫ r = gr)
    (hp' : gp ≫ cover.f i = q') (hr' : gr ≫ cover.f j = q') :
    pullHom (F := schemeRealizationsPseudofunctor P rank) (markedNativeHom P generators rank D q p r hp hr) g gp gr hgp hgr =
      markedNativeHom P generators rank D q' gp gr hp' hr' := by
  subst gp
  subst gr
  subst q'
  let eI := markedCommonPullbackIso P generators rank b (cover.f i) (D.obj i)
    q p hp g (g ≫ q) rfl (g ≫ p) rfl hp'
  let eJ := markedCommonPullbackIso P generators rank b (cover.f j) (D.obj j)
    q r hr g (g ≫ q) rfl (g ≫ r) rfl hr'
  let pulled := (schemeMarkedBaseCongrFunctor P generators rank (markedCommonBase b q (g ≫ q) g rfl)).map
    ((schemeMarkedPullback P generators rank g (q ≫ b)).map (D.iso q p r hp hr).hom)
  have unique := (schemeMarked_hom_subsingleton P generators rank _ _).elim
    (eI.inv ≫ pulled ≫ eJ.hom) (D.iso (g ≫ q) (g ≫ p) (g ≫ r) hp' hr').hom
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    have raw := congrArg (fun m => m.hom.realization.hom.onSort s) unique
    dsimp only at raw
    simp only [pullHom, op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
    exact raw

/-- Original local marked objects determine native structured descent.
All native descent identities are proved from marking rigidity. -/
def markedNativeDescent {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b) : FppfRealizationDescentData P rank cover where
  obj := markedNativeObject P generators rank D
  hom _ q _ _ p r hp hr := markedNativeHom P generators rank D q p r hp hr
  pullHom_hom _ _ g q q' hq _ _ p r hp hr gp gr hgp hgr :=
    markedNativeHom_pull P generators rank D g q q' hq p r hp hr gp gr hgp hgr _ _
  hom_self _ q _ p hp := markedNativeHom_self P generators rank D q p hp
  hom_comp _ q _ _ _ p r t hp hr ht := markedNativeHom_comp P generators rank D q p r t hp hr ht

/-- Compose the two actual module pullbacks along a commuting test triangle. -/
private def moduleCompositeIso {X U T : Scheme.{u}} (f : U ⟶ X)
    (p : T ⟶ U) (q : T ⟶ X) (hp : p ≫ f = q) (M : X.Modules) :
    (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj M) ≅
      (Scheme.Modules.pullback q).obj M := by
  subst q
  exact (Scheme.Modules.pullbackComp p f).app M

/-- The quasi-coherent pseudofunctor comparison retains the actual module comparison. -/
private theorem quasiCoherentComposite_hom {X U T : Scheme.{u}} (f : U ⟶ X)
    (p : T ⟶ U) (q : T ⟶ X) (hp : p ≫ f = q)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) :
    ((quasiCoherentModulesPseudofunctor.mapComp' f.op.toLoc p.op.toLoc q.op.toLoc
      (congrArg (fun h => h.op.toLoc) hp)).inv.toNatTrans.app M).hom =
      (moduleCompositeIso f p q hp M.obj).hom := by
  subst q
  simp only [op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  rfl

/-- Apply a fiber functor to the inverse pseudofunctor composition comparison. -/
private def abstractModuleCompositeIso {C : Type*} [Category* C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {X U T : C}
    (f : U ⟶ X) (p : T ⟶ U) (q : T ⟶ X) (hp : p ≫ f = q)
    (M : F.obj (.mk (op X))) {A : Type*} [Category* A] (H : F.obj (.mk (op T)) ⥤ A) :
    H.obj ((F.map p.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj M)) ≅
      H.obj ((F.map q.op.toLoc).toFunctor.obj M) :=
  H.mapIso (((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc p.op.toLoc q.op.toLoc
    (congrArg (fun h => h.op.toLoc) hp))).app M).symm)

/-- The fiber-functor comparison has the original mapped composition morphism. -/
private theorem abstractModuleCompositeIso_hom {C : Type*} [Category* C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {X U T : C}
    (f : U ⟶ X) (p : T ⟶ U) (q : T ⟶ X) (hp : p ≫ f = q)
    (M : F.obj (.mk (op X))) {A : Type*} [Category* A] (H : F.obj (.mk (op T)) ⥤ A) :
    (abstractModuleCompositeIso F f p q hp M H).hom =
      H.map ((F.mapComp' f.op.toLoc p.op.toLoc q.op.toLoc
        (congrArg (fun h => h.op.toLoc) hp)).inv.toNatTrans.app M) := rfl

/-- Canonical descent transitions are the two comparison morphisms through the common test. -/
private theorem abstractModuleTransition {C : Type*} [Category* C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {X T : C} {I : Type*} {U : I → C}
    (f : ∀ i, U i ⟶ X) (q : T ⟶ X) {i j : I}
    (p : T ⟶ U i) (r : T ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q)
    (M : F.obj (.mk (op X))) {A : Type*} [Category* A] (H : F.obj (.mk (op T)) ⥤ A) :
    H.map (((F.toDescentData f).obj M).hom (i₁ := i) (i₂ := j) q p r hp hr) =
      (abstractModuleCompositeIso F (f i) p q hp M H).hom ≫
        (abstractModuleCompositeIso F (f j) r q hr M H).inv := by
  change H.map (_ ≫ _) = _
  rw [H.map_comp]
  rfl

/-- The quasi-coherent comparison viewed in the actual module-sheaf category. -/
private def quasiCoherentModuleCompositeIso {X U T : Scheme.{u}} (f : U ⟶ X)
    (p : T ⟶ U) (q : T ⟶ X) (hp : p ≫ f = q)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) :
    (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj M.obj) ≅
      (Scheme.Modules.pullback q).obj M.obj :=
  abstractModuleCompositeIso quasiCoherentModulesPseudofunctor f p q hp M
    (ObjectProperty.ι (fun N : T.Modules => IsQuasiCoherentModule N))

/-- Identify the underlying quasi-coherent comparison with the actual sheaf comparison. -/
private theorem quasiCoherentModuleCompositeIso_hom {X U T : Scheme.{u}} (f : U ⟶ X)
    (p : T ⟶ U) (q : T ⟶ X) (hp : p ≫ f = q)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) :
    (quasiCoherentModuleCompositeIso f p q hp M).hom =
      (moduleCompositeIso f p q hp M.obj).hom :=
  (abstractModuleCompositeIso_hom quasiCoherentModulesPseudofunctor f p q hp M
    (ObjectProperty.ι (fun N : T.Modules => IsQuasiCoherentModule N))).trans
      (quasiCoherentComposite_hom f p q hp M)

/-- Factor the canonical underlying transition through the common pullback. -/
private theorem quasiCoherentTransition_iso {X T : Scheme.{u}} {I : Type v} {U : I → Scheme.{u}}
    (f : ∀ i, U i ⟶ X) (q : T ⟶ X) {i j : I}
    (p : T ⟶ U i) (r : T ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) :
    ((((quasiCoherentModulesPseudofunctor.toDescentData f).obj M).hom (i₁ := i) (i₂ := j) q p r hp hr).hom) =
      (quasiCoherentModuleCompositeIso (f i) p q hp M).hom ≫
        (quasiCoherentModuleCompositeIso (f j) r q hr M).inv :=
  abstractModuleTransition quasiCoherentModulesPseudofunctor f q p r hp hr M
    (ObjectProperty.ι (fun N : T.Modules => IsQuasiCoherentModule N))

/-- Named free-source pullback comparisons commute with composition. -/
private theorem freeCommon_comp {X U T : Scheme.{u}} (f : U ⟶ X)
    (p : T ⟶ U) (q : T ⟶ X) (hp : p ≫ f = q) (m : ℕ) :
    (Scheme.Modules.pullback p).map (freeModuleSheafPullbackIso f m).hom ≫
        (freeModuleSheafPullbackIso p m).hom =
      (quasiCoherentModuleCompositeIso f p q hp (markedDescentFree X m)).hom ≫
        (freeModuleSheafPullbackIso q m).hom := by
  have raw : (Scheme.Modules.pullback p).map (freeModuleSheafPullbackIso f m).hom ≫
      (freeModuleSheafPullbackIso p m).hom =
      (moduleCompositeIso f p q hp (freeModuleSheaf X m)).hom ≫
        (freeModuleSheafPullbackIso q m).hom := by
    subst q
    exact freeModuleSheafPullbackIso_comp f p m
  exact raw.trans (congrArg (fun h => h ≫ (freeModuleSheafPullbackIso q m).hom)
    (quasiCoherentModuleCompositeIso_hom f p q hp (markedDescentFree X m)).symm)

/-- The actual canonical module transition identifies the named free
sources obtained from either original covering component. -/
theorem markedFreeCommon_transition {X T : Scheme.{u}} {I : Type v} {U : I → Scheme.{u}}
    (f : ∀ i, U i ⟶ X) (q : T ⟶ X) {i j : I}
    (p : T ⟶ U i) (r : T ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q) (m : ℕ) :
    ((((quasiCoherentModulesPseudofunctor.toDescentData f).obj
      (markedDescentFree X m)).hom (i₁ := i) (i₂ := j) q p r hp hr).hom) ≫
        ((Scheme.Modules.pullback r).map (freeModuleSheafPullbackIso (f j) m).hom ≫
          (freeModuleSheafPullbackIso r m).hom) =
      (Scheme.Modules.pullback p).map (freeModuleSheafPullbackIso (f i) m).hom ≫
        (freeModuleSheafPullbackIso p m).hom := by
  let eI := quasiCoherentModuleCompositeIso (f i) p q hp (markedDescentFree X m)
  let eJ := quasiCoherentModuleCompositeIso (f j) r q hr (markedDescentFree X m)
  have hi : (Scheme.Modules.pullback p).map (freeModuleSheafPullbackIso (f i) m).hom ≫
      (freeModuleSheafPullbackIso p m).hom = eI.hom ≫ (freeModuleSheafPullbackIso q m).hom :=
    freeCommon_comp (f i) p q hp m
  have hj : (Scheme.Modules.pullback r).map (freeModuleSheafPullbackIso (f j) m).hom ≫
      (freeModuleSheafPullbackIso r m).hom = eJ.hom ≫ (freeModuleSheafPullbackIso q m).hom :=
    freeCommon_comp (f j) r q hr m
  have ht : ((((quasiCoherentModulesPseudofunctor.toDescentData f).obj
      (markedDescentFree X m)).hom (i₁ := i) (i₂ := j) q p r hp hr).hom) = eI.hom ≫ eJ.inv :=
    quasiCoherentTransition_iso f q p r hp hr (markedDescentFree X m)
  calc
    _ = (eI.hom ≫ eJ.inv) ≫
        ((Scheme.Modules.pullback r).map (freeModuleSheafPullbackIso (f j) m).hom ≫
          (freeModuleSheafPullbackIso r m).hom) := congrArg (fun z => z ≫ _) ht
    _ = (eI.hom ≫ eJ.inv) ≫ (eJ.hom ≫ (freeModuleSheafPullbackIso q m).hom) :=
      congrArg (fun z => (eI.hom ≫ eJ.inv) ≫ z) hj
    _ = eI.hom ≫ (freeModuleSheafPullbackIso q m).hom := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := hi.symm

/-- Transfer marking preservation through the two named free-source comparisons. -/
private theorem compatibleOfFreeComparisons {C : Type*} [Category* C]
    {A B O M N : C} (a : A ≅ O) (b : B ≅ O) (t : A ⟶ B)
    (source : t ≫ b.hom = a.hom) (mi : A ⟶ M) (mj : B ⟶ N) (m : M ⟶ N)
    (preserves : (a.inv ≫ mi) ≫ m = b.inv ≫ mj) : mi ≫ m = t ≫ mj := by
  calc
    _ = a.hom ≫ ((a.inv ≫ mi) ≫ m) := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = a.hom ≫ (b.inv ≫ mj) := congrArg (fun z => a.hom ≫ z) preserves
    _ = (t ≫ b.hom) ≫ (b.inv ≫ mj) := by rw [source]
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Applying the carrier strong transformation retains exactly the
original marked overlap map on the actual sheaf carriers. -/
theorem markedNativeCarrierTransition {X T : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b) (s : sig.SortType)
    (q : T ⟶ X) {i j : cover.I₀} (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (((strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).obj
      (markedNativeDescent P generators rank D)).hom (i₁ := i) (i₂ := j) q p r hp hr).hom =
      (D.iso q p r hp hr).hom.hom.realization.hom.onSort s := by
  change (𝟙 _ ≫ (D.iso q p r hp hr).hom.hom.realization.hom.onSort s ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id]

/-- Assemble compatible component maps into an actual descent-data morphism. -/
private def abstractDescentMorphism {C : Type*} [Category* C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {X : C} {I : Type*} {U : I → C}
    (f : ∀ i, U i ⟶ X) (M : F.obj (.mk (op X))) (N : F.DescentData f)
    (m : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ⟶ N.obj i)
    (compatible : ∀ {T : C} (q : T ⟶ X) {i j : I}
      (p : T ⟶ U i) (r : T ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q),
      (F.map p.op.toLoc).toFunctor.map (m i) ≫ N.hom q p r hp hr =
        ((F.toDescentData f).obj M).hom q p r hp hr ≫ (F.map r.op.toLoc).toFunctor.map (m j)) :
    (F.toDescentData f).obj M ⟶ N where
  hom := m
  comm _ q _ _ p r hp hr := compatible q p r hp hr

/-- Assemble compatible actual module-sheaf maps in quasi-coherent descent. -/
private def moduleDescentMorphism {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) (N : FppfModuleDescentData cover)
    (m : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj M.obj ⟶ (N.obj i).obj)
    (compatible : ∀ {T : Scheme.{u}} (q : T ⟶ X) {i j : cover.I₀}
      (p : T ⟶ cover.X i) (r : T ⟶ cover.X j) (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (m i) ≫ (N.hom q p r hp hr).hom =
        (((fppfModuleComparison cover).obj M).hom q p r hp hr).hom ≫
          (Scheme.Modules.pullback r).map (m j)) :
    (fppfModuleComparison cover).obj M ⟶ N :=
  abstractDescentMorphism quasiCoherentModulesPseudofunctor cover.f M N
    (fun i => ObjectProperty.homMk (m i)) (fun {_} q {_ _} p r hp hr => by
      apply ObjectProperty.hom_ext
      exact compatible q p r hp hr)

/-- Original overlap marking preservation and canonical named free-source
comparison give compatibility of the actual module maps. -/
theorem markedLocalMarking_compatible {X T : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b) (s : sig.SortType)
    (q : T ⟶ X) {i j : cover.I₀} (p : T ⟶ cover.X i) (r : T ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map
      ((freeModuleSheafPullbackIso (cover.f i) (generators s)).hom ≫ (D.obj i).obj.marking s) ≫
        (D.iso q p r hp hr).hom.hom.realization.hom.onSort s =
      (((fppfModuleComparison cover).obj (markedDescentFree X (generators s))).hom
        (i₁ := i) (i₂ := j) q p r hp hr).hom ≫
          (Scheme.Modules.pullback r).map
            ((freeModuleSheafPullbackIso (cover.f j) (generators s)).hom ≫ (D.obj j).obj.marking s) := by
  let a := (Scheme.Modules.pullback p).mapIso
    (freeModuleSheafPullbackIso (cover.f i) (generators s)) ≪≫
      freeModuleSheafPullbackIso p (generators s)
  let c := (Scheme.Modules.pullback r).mapIso
    (freeModuleSheafPullbackIso (cover.f j) (generators s)) ≪≫
      freeModuleSheafPullbackIso r (generators s)
  let mi := (Scheme.Modules.pullback p).map
    ((freeModuleSheafPullbackIso (cover.f i) (generators s)).hom ≫ (D.obj i).obj.marking s)
  let mj := (Scheme.Modules.pullback r).map
    ((freeModuleSheafPullbackIso (cover.f j) (generators s)).hom ≫ (D.obj j).obj.marking s)
  let t := (((fppfModuleComparison cover).obj
    (markedDescentFree X (generators s))).hom (i₁ := i) (i₂ := j) q p r hp hr).hom
  let m := (D.iso q p r hp hr).hom.hom.realization.hom.onSort s
  refine compatibleOfFreeComparisons a c t
    (markedFreeCommon_transition cover.f q p r hp hr (generators s)) mi mj m ?_
  have h := (D.iso q p r hp hr).hom.hom.preserves s
  change ((freeModuleSheafPullbackIso p (generators s)).inv ≫
    (Scheme.Modules.pullback p).map ((D.obj i).obj.marking s)) ≫ m =
      (freeModuleSheafPullbackIso r (generators s)).inv ≫
        (Scheme.Modules.pullback r).map ((D.obj j).obj.marking s) at h
  simpa only [a, c, mi, mj, Iso.trans_inv, Functor.mapIso_inv, Functor.map_comp,
    Category.assoc, Iso.map_inv_hom_id_assoc] using h

/-- The actual local named markings form a native compatible module
descent morphism from the original globally named free sheaf. -/
def markedNativeMarking {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b) (s : sig.SortType) :
    (fppfModuleComparison cover).obj (markedDescentFree X (generators s)) ⟶
      (strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).obj
        (markedNativeDescent P generators rank D) :=
  moduleDescentMorphism cover (markedDescentFree X (generators s))
    ((strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).obj
      (markedNativeDescent P generators rank D))
    (fun i => (freeModuleSheafPullbackIso (cover.f i) (generators s)).hom ≫ (D.obj i).obj.marking s)
    (fun {_} q {_ _} p r hp hr => by
      rw [markedNativeCarrierTransition P generators rank D s q p r hp hr]
      exact markedLocalMarking_compatible P generators rank D s q p r hp hr)

/-- Genuine local marked objects and isomorphisms give the exact native
input of effective actual marked object descent. -/
def markedGluingDescentData {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b) :
    MarkedObjectDescentData P generators rank cover where
  realization := markedNativeDescent P generators rank D
  marking := markedNativeMarking P generators rank D
  epi s i := by
    change Epi ((freeModuleSheafPullbackIso (cover.f i) (generators s)).hom ≫ (D.obj i).obj.marking s)
    letI := (D.obj i).property s
    infer_instance

/-- Effective descent of these actual local objects retains the prescribed
original base map, by its original covering-family equalities. -/
theorem markedGluingBase_eq {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b) :
    markedObjectDescentBase P generators rank cover (markedGluingDescentData P generators rank D) = b := by
  apply fppfCover_hom_ext cover
  intro i
  exact markedObjectDescent_base P generators rank cover (markedGluingDescentData P generators rank D) i

/-- The original local marked objects glue to an actual marked object
over the prescribed original base, through native effective descent. -/
def markedGluingObject {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b) : SchemeMarkedRealization P generators rank b :=
  (schemeMarkedBaseCongrFunctor P generators rank (markedGluingBase_eq P generators rank D)).obj
    (markedObjectDescent P generators rank cover (markedGluingDescentData P generators rank D))

/-- The actual glued object restricts to each original local marked
object, preserving its original named marking and full primitive structure. -/
def markedGluingObject_iso {X : Scheme.{u}} {cover : FppfCover.{u,v} X}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedLocalGluingData P generators rank cover b) (i : cover.I₀) :
    (schemeMarkedPullback P generators rank (cover.f i) b).obj
      (markedGluingObject P generators rank D) ≅ D.obj i := by
  let native := markedGluingDescentData P generators rank D
  let localObject := markedDescentLocalObject P generators rank cover native i
  let localIso : localObject ≅ D.obj i := schemeMarkedIsoMk P generators rank
    localObject (D.obj i) (Iso.refl _) (fun s => by
      change ((freeModuleSheafPullbackIso (cover.f i) (generators s)).inv ≫
        ((freeModuleSheafPullbackIso (cover.f i) (generators s)).hom ≫ (D.obj i).obj.marking s)) ≫
          𝟙 _ = (D.obj i).obj.marking s
      simp only [Iso.inv_hom_id_assoc, Category.comp_id])
  exact markedObjectDescent_iso P generators rank cover native i ≪≫ localIso

/-- Genuine marked gluing data on a scheme open cover. -/
abbrev MarkedOpenLocalGluingData {X : Scheme.{u}} (cover : Scheme.OpenCover.{v} X)
    (b : X ⟶ Spec (CommRingCat.of k)) :=
  MarkedLocalGluingData P generators rank (effectiveOpenCoverAsFppf cover) b

/-- Actual gluing of the original marked objects on an open cover. -/
def markedOpenGluingObject {X : Scheme.{u}} (cover : Scheme.OpenCover.{v} X)
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedOpenLocalGluingData P generators rank cover b) : SchemeMarkedRealization P generators rank b :=
  markedGluingObject P generators rank D

/-- Actual restriction of marked open-cover gluing to its original component. -/
def markedOpenGluingObject_iso {X : Scheme.{u}} (cover : Scheme.OpenCover.{v} X)
    {b : X ⟶ Spec (CommRingCat.of k)}
    (D : MarkedOpenLocalGluingData P generators rank cover b) (i : cover.I₀) :
    (schemeMarkedPullback P generators rank (cover.f i) b).obj
      (markedOpenGluingObject P generators rank cover D) ≅ D.obj i :=
  markedGluingObject_iso P generators rank D i

end
end SHIGURE.RealizationFamilies.Marked
