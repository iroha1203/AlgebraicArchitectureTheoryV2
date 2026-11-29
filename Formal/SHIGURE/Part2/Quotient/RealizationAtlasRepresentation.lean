import Formal.SHIGURE.Part2.Quotient.RegularQuotientCharts
import Formal.SHIGURE.Part2.Quotient.RealizationFrameTransformation
import Formal.SHIGURE.Part2.Quotient.BasedPointIsomorphisms
import Formal.SHIGURE.Part2.Schemes.PseudofunctorEquivalenceOfFibers

/-! # Actual frame representation of the realization atlas

The two-fiber of the universal based family over an actual realization
retains its actual universal pullback comparison. Transporting the
universal bases identifies it with the actual carrier-frame scheme.

## Implementation notes
The universal frame constructs an actual iso-comma point. Its scheme
point gives the forward transformation. Native basis cancellation checks
the full groupoid classification; projection comparisons retain the
original frame-scheme morphism to the test scheme.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The actual universal based family supplies the first atlas leg. -/
def basedAtlasPointLeg : (representedScheme (basedScheme P rank)).StrongTrans
    (schemeRealizationCorePseudofunctor P rank) :=
  schemePoint _ (realizationFiberObject P rank (basedUniversal P rank))

/-- The actual test two-fiber of the universal based family over E. -/
def basedAtlasFiber {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : SchemePF.{u} :=
  twoFiberProduct (basedAtlasPointLeg P rank)
    (schemePoint _ (realizationFiberObject P rank E))

/-- An actual all-base core isomorphism retains its original primitive-structure isomorphism. -/
private def atlasStructureIso {U : Scheme.{u}}
    {A B : Core (allSchemeRealizations P rank U)} (i : A ⟶ B) : A.of.obj.2 ≅ B.of.obj.2 where
  hom := i.iso.hom.hom.2
  inv := i.iso.inv.hom.2
  hom_inv_id := congrArg (fun f : A.of ⟶ A.of => f.hom.2) i.iso.hom_inv_id
  inv_hom_id := congrArg (fun f : B.of ⟶ B.of => f.hom.2) i.iso.inv_hom_id

/-- An actual base equality and primitive-structure isomorphism give their
original all-base realization-core isomorphism. -/
private def atlasCoreHom {U : Scheme.{u}} {b c : U ⟶ Spec (CommRingCat.of k)}
    (A : SchemeRealization P rank b) (B : SchemeRealization P rank c) (base : b = c)
    (i : A.obj ≅ B.obj) : realizationCoreObject P rank A ⟶ realizationCoreObject P rank B :=
  ⟨ObjectProperty.isoMk _ (Iso.prod (eqToIso (congrArg Discrete.mk base)) i)⟩

omit [Finite sig.SortType] in
/-- The carrier maps of this core arrow are the original structure maps. -/
private theorem atlasCoreHom_onSort {U : Scheme.{u}} {b c : U ⟶ Spec (CommRingCat.of k)}
    (A : SchemeRealization P rank b) (B : SchemeRealization P rank c) (base : b = c)
    (i : A.obj ≅ B.obj) (s : sig.SortType) :
    (atlasCoreHom P rank A B base i).iso.hom.hom.2.onSort s = i.hom.onSort s := rfl

/-- The universal frame reads the actual pulled-back realization over the frame scheme. -/
private def atlasUniversalTarget {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    Marked.SchemeBasedRealization P rank ((frameScheme P rank E).hom ≫ b) :=
  basedFrameRealization P rank E (frameScheme P rank E).hom
    (framePointOverEquiv P rank E (frameScheme P rank E) (𝟙 _))

/-- The actual coefficient map pulls back the actual universal based family. -/
private def atlasUniversalSource {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    Marked.SchemeBasedRealization P rank ((frameScheme P rank E).hom ≫ b) :=
  basedRealizationOfPoint P rank (frameCoefficientMap P rank E)

/-- The coefficient classifier produces an actual marking-preserving
isomorphism between these actual universal pullback families. -/
private def atlasUniversalMarkedIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    basedMarkedRealization P rank (atlasUniversalSource P rank E) ≅
      basedMarkedRealization P rank (atlasUniversalTarget P rank E) :=
  Classical.choice ((basedPoint_eq_iff_nonempty_markedIso P rank
    (atlasUniversalSource P rank E) (atlasUniversalTarget P rank E)).mp (by
      apply (basedRealizationOfPoint_point P rank (frameCoefficientMap P rank E)).trans
      unfold frameCoefficientMap
      rfl))

/-- The actual coefficient map has the original frame-scheme coefficient base. -/
private theorem atlasCoefficient_over {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    (frameCoefficientMap P rank E).left ≫ basedSchemeBase P rank =
      (frameScheme P rank E).hom ≫ b := Over.w (frameCoefficientMap P rank E)

/-- Read only the actual tensor structure of the marked comparison. -/
private def atlasUniversalStructureIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    ((schemeRealizationPullback P rank (basedSchemeBase P rank)
      (frameCoefficientMap P rank E).left).obj (basedUniversal P rank)).obj ≅
      ((schemeRealizationPullback P rank b (frameScheme P rank E).hom).obj E).obj :=
  (ObjectProperty.ι (schemeRealizationProperty P rank ((frameScheme P rank E).hom ≫ b))).mapIso
    (basedMarkedIsoRealization P rank (atlasUniversalSource P rank E)
      (atlasUniversalTarget P rank E) (atlasUniversalMarkedIso P rank E))

/-- The marked comparison supplies the original all-base core arrow. -/
private def atlasUniversalCoreHom {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    realizationCoreObject P rank
      ((schemeRealizationPullback P rank (basedSchemeBase P rank)
        (frameCoefficientMap P rank E).left).obj (basedUniversal P rank)) ⟶
    realizationCoreObject P rank
      ((schemeRealizationPullback P rank b (frameScheme P rank E).hom).obj E) :=
  atlasCoreHom P rank _ _ (atlasCoefficient_over P rank E) (atlasUniversalStructureIso P rank E)

/-- The universal frame gives an actual object of the original atlas
iso-comma two-fiber, with its original two scheme projections. -/
def basedAtlasUniversalPoint {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : Fiber (basedAtlasFiber P rank E) (frameScheme P rank E).left := by
  refine ⟨⟨ULift.up (Discrete.mk (frameCoefficientMap P rank E).left),
    ULift.up (Discrete.mk (frameScheme P rank E).hom), atlasUniversalCoreHom P rank E⟩, ?_⟩
  change IsIso (C := Core (allSchemeRealizations P rank (frameScheme P rank E).left))
    (atlasUniversalCoreHom P rank E)
  infer_instance

/-- Read the original coefficient projection without unfolding its marked comparison. -/
@[simp] theorem basedAtlasUniversalPoint_left {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (basedAtlasUniversalPoint P rank E).obj.left.down.as = (frameCoefficientMap P rank E).left := rfl

/-- Read the original frame projection without unfolding its marked comparison. -/
@[simp] theorem basedAtlasUniversalPoint_right {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (basedAtlasUniversalPoint P rank E).obj.right.down.as = (frameScheme P rank E).hom := rfl

/-- Each actual atlas-fiber comparison is the original all-base core arrow. -/
private def atlasFiberCoreHom {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) :
    realizationCoreObject P rank
        ((schemeRealizationPullback P rank (basedSchemeBase P rank) x.obj.left.down.as).obj
          (basedUniversal P rank)) ⟶
      realizationCoreObject P rank
        ((schemeRealizationPullback P rank b x.obj.right.down.as).obj E) := x.obj.hom

/-- The actual universal bases transported through the original fiber
comparison are actual frames of the original pulled-back realization. -/
def atlasFiberFrames {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) :
    Frames P rank E x.obj.right.down.as := fun s =>
  (basedRealizationPullback P rank (universalBasedRealization P rank) x.obj.left.down.as).basis s ≪≫
    schemeTensorCarrierIso (atlasStructureIso P rank (atlasFiberCoreHom P rank E x)) s

/-- On the actual universal comma point, the transported bases are exactly
its original universal carrier frame. -/
theorem atlasFiberFrames_universal {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    atlasFiberFrames P rank E (basedAtlasUniversalPoint P rank E) =
      framePointOverEquiv P rank E (frameScheme P rank E) (𝟙 _) := by
  funext s
  apply Iso.ext
  change ((atlasUniversalSource P rank E).basis s).hom ≫
      (basedMarkedIsoRealization P rank (atlasUniversalSource P rank E)
        (atlasUniversalTarget P rank E) (atlasUniversalMarkedIso P rank E)).hom.hom.onSort s =
    ((atlasUniversalTarget P rank E).basis s).hom
  exact basedMarkedIsoRealization_preserves P rank _ _ _ s

omit [Finite sig.SortType] in
/-- Every original all-base core arrow retains its actual coefficient-base equality. -/
private theorem atlasCoreBaseEq {U : Scheme.{u}} {b c : U ⟶ Spec (CommRingCat.of k)}
    (A : SchemeRealization P rank b) (B : SchemeRealization P rank c)
    (i : realizationCoreObject P rank A ⟶ realizationCoreObject P rank B) : b = c :=
  Discrete.eq_of_hom i.iso.hom.hom.1

/-- Transfer actual bases through the original core comparison, retaining
its original target realization. -/
private def atlasTransportedBased {U : Scheme.{u}} {b c : U ⟶ Spec (CommRingCat.of k)}
    (A : Marked.SchemeBasedRealization P rank b) (B : SchemeRealization P rank c)
    (i : realizationCoreObject P rank A.realization ⟶ realizationCoreObject P rank B) :
    Marked.SchemeBasedRealization P rank c where
  realization := B
  basis s := A.basis s ≪≫ schemeTensorCarrierIso (atlasStructureIso P rank i) s

/-- The original core comparison preserves the coefficient point in its
actual transported bases; only its actual base equality is transported. -/
private theorem atlasTransportedBased_point {U : Scheme.{u}}
    {b c : U ⟶ Spec (CommRingCat.of k)} (A : Marked.SchemeBasedRealization P rank b)
    (B : SchemeRealization P rank c)
    (i : realizationCoreObject P rank A.realization ⟶ realizationCoreObject P rank B) :
    basedPoint P rank (atlasTransportedBased P rank A B i) =
      basedPoint P rank (basedRealizationBaseCongr P rank
        (atlasCoreBaseEq P rank A.realization B i) A) := by
  let A' := basedRealizationBaseCongr P rank (atlasCoreBaseEq P rank A.realization B i) A
  let B' := atlasTransportedBased P rank A B i
  let e : A'.realization ≅ B :=
    ObjectProperty.isoMk (schemeRealizationProperty P rank c) (atlasStructureIso P rank i)
  let em := basedMarkedIsoOfRealizationIso P rank A' B' e (fun _ => rfl)
  exact (basedPoint_eq_of_markedIso P rank A' B' em).symm

/-- Transporting the actual universal bases recovers the original
coefficient morphism of every original atlas-fiber object. -/
theorem atlasFiberFrames_coefficient {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) :
    (basedPoint P rank (basedFrameRealization P rank E x.obj.right.down.as
      (atlasFiberFrames P rank E x))).left = x.obj.left.down.as := by
  let A := basedRealizationPullback P rank (universalBasedRealization P rank) x.obj.left.down.as
  let B := (schemeRealizationPullback P rank b x.obj.right.down.as).obj E
  let i := atlasFiberCoreHom P rank E x
  let xp : Over.mk (x.obj.right.down.as ≫ b) ⟶ Over.mk (basedSchemeBase P rank) :=
    Over.homMk x.obj.left.down.as (atlasCoreBaseEq P rank A.realization B i)
  have hp := atlasTransportedBased_point P rank A B i
  have hs : basedPoint P rank (basedRealizationBaseCongr P rank
      (atlasCoreBaseEq P rank A.realization B i) A) = xp :=
    basedRealizationOfPoint_point P rank xp
  change (basedPoint P rank (atlasTransportedBased P rank A B i)).left = xp.left
  exact congrArg (fun f => f.left) (hp.trans hs)

omit [Finite sig.SortType] in
/-- Actual bases cancel from actual carrier maps, so their transported
images determine the original all-base realization-core comparison. -/
private theorem atlasCoreHom_eq_of_basis {U : Scheme.{u}}
    {b c : U ⟶ Spec (CommRingCat.of k)} (A : Marked.SchemeBasedRealization P rank b)
    (B : SchemeRealization P rank c)
    (i j : realizationCoreObject P rank A.realization ⟶ realizationCoreObject P rank B)
    (equal : ∀ s, (A.basis s).hom ≫ i.iso.hom.hom.2.onSort s =
      (A.basis s).hom ≫ j.iso.hom.hom.2.onSort s) : i = j := by
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    exact (cancel_epi (A.basis s).hom).mp (equal s)

omit [Finite sig.SortType] in
/-- The original core composition constraint reads the actual inverse
module-pullback composition on every carrier. -/
private theorem atlasPF_comp_hom_onSort {T U V : Scheme.{u}}
    (A : Core (allSchemeRealizations P rank T)) (f : U ⟶ T) (g : V ⟶ U) (s : sig.SortType) :
    (((schemeRealizationCorePseudofunctor P rank).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app A).iso.hom.hom.2.onSort s =
      (Scheme.Modules.pullbackComp g f).inv.app (A.of.obj.2.carrier s) := by
  change (Scheme.Modules.pullbackComp g f).inv.app (A.of.obj.2.carrier s) ≫ 𝟙 _ = _
  exact Category.comp_id _

omit [Finite sig.SortType] in
/-- The inverse core composition constraint retains the actual positive
module-pullback composition on every carrier. -/
private theorem atlasPF_comp_inv_onSort {T U V : Scheme.{u}}
    (A : Core (allSchemeRealizations P rank T)) (f : U ⟶ T) (g : V ⟶ U) (s : sig.SortType) :
    (((schemeRealizationCorePseudofunctor P rank).mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app A).iso.hom.hom.2.onSort s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.of.obj.2.carrier s) := by
  change 𝟙 _ ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.of.obj.2.carrier s) = _
  exact Category.id_comp _

omit [Finite sig.SortType] in
/-- The original core pullback acts on each carrier by actual module pullback. -/
private theorem atlasPF_map_onSort {T U : Scheme.{u}}
    {A B : Core (allSchemeRealizations P rank T)} (i : A ⟶ B) (f : U ⟶ T) (s : sig.SortType) :
    (((schemeRealizationCorePseudofunctor P rank).map f.op.toLoc).toFunctor.map i).iso.hom.hom.2.onSort s =
      (Scheme.Modules.pullback f).map (i.iso.hom.hom.2.onSort s) := rfl

omit [Finite sig.SortType] in
/-- The marked pullback comparison retains the actual successive free
basis comparison before reading the target inverse module comparison. -/
private theorem atlasBasis_comp_inv {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (A : Marked.SchemeBasedRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) (s : sig.SortType) :
    ((basedRealizationPullback P rank A (g ≫ f)).basis s).hom ≫
      (Scheme.Modules.pullbackComp g f).inv.app (A.realization.obj.carrier s) =
    (freeModuleSheafPullbackIso g (rank s)).inv ≫
      (Scheme.Modules.pullback g).map ((basedRealizationPullback P rank A f).basis s).hom := by
  have h := ((Marked.schemeMarkedPullbackComp P rank rank f g b).hom.app
    (basedMarkedRealization P rank A)).hom.preserves s
  rw [Marked.schemeMarkedPullbackComp_hom_onSort] at h
  change ((freeModuleSheafPullbackIso g (rank s)).inv ≫
    (Scheme.Modules.pullback g).map ((basedRealizationPullback P rank A f).basis s).hom) ≫
      (Scheme.Modules.pullbackComp g f).hom.app (A.realization.obj.carrier s) =
        ((basedRealizationPullback P rank A (g ≫ f)).basis s).hom at h
  have hc := congrArg (fun z => z ≫ (Scheme.Modules.pullbackComp g f).inv.app
    (A.realization.obj.carrier s)) h
  change (((freeModuleSheafPullbackIso g (rank s)).inv ≫
    (Scheme.Modules.pullback g).map ((basedRealizationPullback P rank A f).basis s).hom) ≫
      (Scheme.Modules.pullbackComp g f).hom.app (A.realization.obj.carrier s)) ≫
        (Scheme.Modules.pullbackComp g f).inv.app (A.realization.obj.carrier s) =
      ((basedRealizationPullback P rank A (g ≫ f)).basis s).hom ≫
        (Scheme.Modules.pullbackComp g f).inv.app (A.realization.obj.carrier s) at hc
  rw [Category.assoc, Iso.hom_inv_id_app] at hc
  exact hc.symm.trans (Category.comp_id _)

/-- Pulling back an actual iso-comma object retains its original
comparison conjugated by the two actual strong naturality maps. -/
private theorem atlasCommaPullback_hom {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (k : a ⟶ b)
    (x : (twoFiberProduct f g).obj a) :
    (((twoFiberProduct f g).map k).toFunctor.obj x).obj.hom =
      (f.naturality k).hom.toNatTrans.app x.obj.left ≫
        (H.map k).toFunctor.map x.obj.hom ≫
          (g.naturality k).inv.toNatTrans.app x.obj.right := rfl

omit [Finite sig.SortType] in
/-- The scheme point of an actual realization reads the actual inverse
core composition constraint in its naturality comparison. -/
private theorem atlasPointNat_hom_onSort {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (A : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) (s : sig.SortType) :
    (((schemePoint _ (realizationFiberObject P rank A)).naturality g.op.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk f))).iso.hom.hom.2.onSort s =
        (Scheme.Modules.pullbackComp g f).inv.app (A.obj.carrier s) := by
  change (((schemeRealizationCorePseudofunctor P rank).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
    (realizationCoreObject P rank A)).iso.hom.hom.2.onSort s = _
  exact atlasPF_comp_hom_onSort P rank _ f g s

omit [Finite sig.SortType] in
/-- The inverse scheme-point naturality comparison reads the actual
positive core composition constraint. -/
private theorem atlasPointNat_inv_onSort {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (A : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) (s : sig.SortType) :
    (((schemePoint _ (realizationFiberObject P rank A)).naturality g.op.toLoc).inv.toNatTrans.app
      (ULift.up (Discrete.mk f))).iso.hom.hom.2.onSort s =
        (Scheme.Modules.pullbackComp g f).hom.app (A.obj.carrier s) := by
  change (((schemeRealizationCorePseudofunctor P rank).mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app
    (realizationCoreObject P rank A)).iso.hom.hom.2.onSort s = _
  exact atlasPF_comp_inv_onSort P rank _ f g s

omit [Finite sig.SortType] in
/-- Reading the original point naturality works for every actual lifted point. -/
private theorem atlasPointNat_hom_raw {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (A : SchemeRealization P rank b)
    (x : Fiber (representedScheme T) U) (f : V ⟶ U) (s : sig.SortType) :
    (((schemePoint _ (realizationFiberObject P rank A)).naturality f.op.toLoc).hom.toNatTrans.app x).iso.hom.hom.2.onSort s =
      (Scheme.Modules.pullbackComp f x.down.as).inv.app (A.obj.carrier s) := by
  rcases x with ⟨⟨g⟩⟩
  exact atlasPointNat_hom_onSort P rank A g f s

omit [Finite sig.SortType] in
/-- The inverse original point naturality works for every actual lifted point. -/
private theorem atlasPointNat_inv_raw {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (A : SchemeRealization P rank b)
    (x : Fiber (representedScheme T) U) (f : V ⟶ U) (s : sig.SortType) :
    (((schemePoint _ (realizationFiberObject P rank A)).naturality f.op.toLoc).inv.toNatTrans.app x).iso.hom.hom.2.onSort s =
      (Scheme.Modules.pullbackComp f x.down.as).hom.app (A.obj.carrier s) := by
  rcases x with ⟨⟨g⟩⟩
  exact atlasPointNat_inv_onSort P rank A g f s

omit [Finite sig.SortType] in
/-- Forgetting a core structure isomorphism reads its actual carrier hom. -/
private theorem atlasCarrierIso_hom {U : Scheme.{u}}
    {A B : Core (allSchemeRealizations P rank U)} (i : A ⟶ B) (s : sig.SortType) :
    (schemeTensorCarrierIso (atlasStructureIso P rank i) s).hom = i.iso.hom.hom.2.onSort s := rfl

/-- The universal basis comparison retains the original universal carrier sheaf. -/
private theorem atlasUniversalBasis_comp_inv {U V : Scheme.{u}}
    (f : U ⟶ basedScheme P rank) (g : V ⟶ U) (s : sig.SortType) :
    ((basedRealizationPullback P rank (universalBasedRealization P rank) (g ≫ f)).basis s).hom ≫
      (Scheme.Modules.pullbackComp g f).inv.app ((basedUniversal P rank).obj.carrier s) =
    (freeModuleSheafPullbackIso g (rank s)).inv ≫
      (Scheme.Modules.pullback g).map
        ((basedRealizationPullback P rank (universalBasedRealization P rank) f).basis s).hom :=
  atlasBasis_comp_inv P rank (universalBasedRealization P rank) f g s

/-- The actual comparison on a pulled-back atlas object has its original
native carrier conjugation formula. -/
private theorem atlasFiberCoreHom_map_onSort {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (x : Fiber (basedAtlasFiber P rank E) U) (f : V ⟶ U) (s : sig.SortType) :
    (atlasFiberCoreHom P rank E (((basedAtlasFiber P rank E).map f.op.toLoc).toFunctor.obj x)).iso.hom.hom.2.onSort s =
      (Scheme.Modules.pullbackComp f x.obj.left.down.as).inv.app ((basedUniversal P rank).obj.carrier s) ≫
        (Scheme.Modules.pullback f).map ((atlasFiberCoreHom P rank E x).iso.hom.hom.2.onSort s) ≫
          (Scheme.Modules.pullbackComp f x.obj.right.down.as).hom.app (E.obj.carrier s) := by
  have h := congrArg (fun i => i.iso.hom.hom.2.onSort s)
    (atlasCommaPullback_hom (basedAtlasPointLeg P rank)
      (schemePoint _ (realizationFiberObject P rank E)) f.op.toLoc x)
  change _ =
    (((schemePoint _ (realizationFiberObject P rank (basedUniversal P rank))).naturality f.op.toLoc).hom.toNatTrans.app x.obj.left).iso.hom.hom.2.onSort s ≫
      (((schemeRealizationCorePseudofunctor P rank).map f.op.toLoc).toFunctor.map x.obj.hom).iso.hom.hom.2.onSort s ≫
        (((schemePoint _ (realizationFiberObject P rank E)).naturality f.op.toLoc).inv.toNatTrans.app x.obj.right).iso.hom.hom.2.onSort s at h
  rw [atlasPointNat_hom_raw, atlasPF_map_onSort, atlasPointNat_inv_raw] at h
  exact h

/-- The original atlas comparison transports its actual universal bases
naturally under every actual scheme pullback. -/
theorem atlasFiberFrames_pullback {T U V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) (f : V ⟶ U) :
    atlasFiberFrames P rank E (((basedAtlasFiber P rank E).map f.op.toLoc).toFunctor.obj x) =
      pullFrames P rank E x.obj.right.down.as f (atlasFiberFrames P rank E x) := by
  funext s
  apply Iso.ext
  change ((basedRealizationPullback P rank (universalBasedRealization P rank)
      (f ≫ x.obj.left.down.as)).basis s).hom ≫ _ =
    (freeModuleSheafPullbackIso f (rank s)).inv ≫
      (Scheme.Modules.pullback f).map
        (((basedRealizationPullback P rank (universalBasedRealization P rank) x.obj.left.down.as).basis s).hom ≫
          (atlasFiberCoreHom P rank E x).iso.hom.hom.2.onSort s) ≫
            (Scheme.Modules.pullbackComp f x.obj.right.down.as).hom.app (E.obj.carrier s)
  rw [atlasCarrierIso_hom, atlasFiberCoreHom_map_onSort, ← Category.assoc,
    atlasUniversalBasis_comp_inv, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]

/-- The actual frame point classified by an original atlas-fiber object. -/
def atlasFiberFramePoint {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) :
    Over.mk x.obj.right.down.as ⟶ frameScheme P rank E :=
  (framePointEquiv P rank E x.obj.right.down.as).symm (atlasFiberFrames P rank E x)

/-- The classified actual frame point has the original transported bases. -/
theorem atlasFiberFramePoint_frames {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) :
    framePointEquiv P rank E x.obj.right.down.as (atlasFiberFramePoint P rank E x) =
      atlasFiberFrames P rank E x := (framePointEquiv P rank E x.obj.right.down.as).apply_symm_apply _

/-- Forgetting the classified frame point retains its actual scheme morphism. -/
def atlasFiberPoint {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) :
    U ⟶ (frameScheme P rank E).left := (atlasFiberFramePoint P rank E x).left

/-- This point has exactly the original test-scheme projection. -/
theorem atlasFiberPoint_projection {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) :
    atlasFiberPoint P rank E x ≫ (frameScheme P rank E).hom = x.obj.right.down.as :=
  Over.w (atlasFiberFramePoint P rank E x)

/-- This point also retains the original primitive-coefficient projection. -/
theorem atlasFiberPoint_coefficient {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) :
    atlasFiberPoint P rank E x ≫ (frameCoefficientMap P rank E).left = x.obj.left.down.as := by
  have h := frameCoefficientMap_points P rank E (Over.mk x.obj.right.down.as) (atlasFiberFramePoint P rank E x)
  change (atlasFiberFramePoint P rank E x).left ≫ (frameCoefficientMap P rank E).left =
    (basedPoint P rank (basedFrameRealization P rank E x.obj.right.down.as
      (framePointEquiv P rank E x.obj.right.down.as (atlasFiberFramePoint P rank E x)))).left at h
  rw [atlasFiberFramePoint_frames] at h
  exact h.trans (atlasFiberFrames_coefficient P rank E x)

/-- Classified actual frame morphisms commute with every test pullback. -/
theorem atlasFiberPoint_pullback {T U V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (basedAtlasFiber P rank E) U) (f : V ⟶ U) :
    atlasFiberPoint P rank E (((basedAtlasFiber P rank E).map f.op.toLoc).toFunctor.obj x) =
      f ≫ atlasFiberPoint P rank E x := by
  have hp : atlasFiberFramePoint P rank E
      (((basedAtlasFiber P rank E).map f.op.toLoc).toFunctor.obj x) =
        (Over.homMk f rfl : Over.mk (f ≫ x.obj.right.down.as) ⟶ Over.mk x.obj.right.down.as) ≫
          atlasFiberFramePoint P rank E x := by
    apply (framePointEquiv P rank E (f ≫ x.obj.right.down.as)).injective
    have hl := atlasFiberFramePoint_frames P rank E
      (((basedAtlasFiber P rank E).map f.op.toLoc).toFunctor.obj x)
    have hr := (framePointEquiv_natural P rank E x.obj.right.down.as f
      (atlasFiberFramePoint P rank E x)).trans
        (congrArg (pullFrames P rank E x.obj.right.down.as f)
          (atlasFiberFramePoint_frames P rank E x))
    exact hl.trans ((atlasFiberFrames_pullback P rank E x f).trans hr.symm)
  exact congrArg (fun q => q.left) hp

/-- The original universal comma point classifies the actual identity
of the original frame scheme. -/
theorem atlasFiberPoint_universal {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    atlasFiberPoint P rank E (basedAtlasUniversalPoint P rank E) = 𝟙 (frameScheme P rank E).left := by
  have h : atlasFiberFramePoint P rank E (basedAtlasUniversalPoint P rank E) = 𝟙 (frameScheme P rank E) := by
    apply (framePointOverEquiv P rank E (frameScheme P rank E)).injective
    exact (atlasFiberFramePoint_frames P rank E (basedAtlasUniversalPoint P rank E)).trans
      (atlasFiberFrames_universal P rank E)
  exact congrArg (fun q => q.left) h

/-- Equal classified actual frame morphisms determine the original
iso-comma objects, including their original realization comparisons. -/
theorem atlasFiberPoint_injective {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : Function.Injective (atlasFiberPoint P rank E (U := U)) := by
  intro x y equal
  have hl : x.obj.left.down.as = y.obj.left.down.as :=
    (atlasFiberPoint_coefficient P rank E x).symm.trans
      ((congrArg (fun f => f ≫ (frameCoefficientMap P rank E).left) equal).trans
        (atlasFiberPoint_coefficient P rank E y))
  have hr : x.obj.right.down.as = y.obj.right.down.as :=
    (atlasFiberPoint_projection P rank E x).symm.trans
      ((congrArg (fun f => f ≫ (frameScheme P rank E).hom) equal).trans
        (atlasFiberPoint_projection P rank E y))
  rcases x with ⟨⟨⟨⟨g₁⟩⟩, ⟨⟨f₁⟩⟩, i₁⟩, hi₁⟩
  rcases y with ⟨⟨⟨⟨g₂⟩⟩, ⟨⟨f₂⟩⟩, i₂⟩, hi₂⟩
  change g₁ = g₂ at hl
  change f₁ = f₂ at hr
  subst g₂
  subst f₂
  let x : Fiber (basedAtlasFiber P rank E) U :=
    ⟨⟨ULift.up (Discrete.mk g₁), ULift.up (Discrete.mk f₁), i₁⟩, hi₁⟩
  let y : Fiber (basedAtlasFiber P rank E) U :=
    ⟨⟨ULift.up (Discrete.mk g₁), ULift.up (Discrete.mk f₁), i₂⟩, hi₂⟩
  have hp : atlasFiberFramePoint P rank E x = atlasFiberFramePoint P rank E y :=
    Over.OverMorphism.ext equal
  have hf : atlasFiberFrames P rank E x = atlasFiberFrames P rank E y :=
    (atlasFiberFramePoint_frames P rank E x).symm.trans
      ((congrArg (framePointEquiv P rank E f₁) hp).trans (atlasFiberFramePoint_frames P rank E y))
  have he : i₁ = i₂ := atlasCoreHom_eq_of_basis P rank
    (basedRealizationPullback P rank (universalBasedRealization P rank) g₁)
    ((schemeRealizationPullback P rank b f₁).obj E) i₁ i₂ (by
      intro s
      have h := congrArg (fun a : Frames P rank E f₁ => (a s).hom) hf
      exact h)
  cases he
  rfl

/-- Every represented fiber is its original lifted discrete category. -/
private instance atlasRepresented_isDiscrete (X : Scheme.{u})
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) : IsDiscrete ((representedScheme X).obj a) where
  subsingleton x y := inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  eq_of_hom f := by
    apply ULift.ext
    apply Discrete.ext
    exact Discrete.eq_of_hom f

/-- An actual comma arrow between discrete source objects forces equality
of both points and of their original comparison arrows. -/
private theorem atlasComma_obj_eq_of_hom {A B C : Type*}
    [Category A] [Category B] [Category C] [IsDiscrete A] [IsDiscrete B]
    (L : A ⥤ C) (R : B ⥤ C) {x y : IsoComma L R} (f : x ⟶ y) : x = y := by
  rcases x with ⟨⟨a, b, i⟩, hi⟩
  rcases y with ⟨⟨a', b', j⟩, hj⟩
  have ha : a = a' := obj_ext_of_isDiscrete f.hom.left
  have hb : b = b' := obj_ext_of_isDiscrete f.hom.right
  subst a'
  subst b'
  have hl : f.hom.left = 𝟙 a := Subsingleton.elim _ _
  have hr : f.hom.right = 𝟙 b := Subsingleton.elim _ _
  have h : j = i := by
    simpa only [hl, hr, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using f.hom.w
  cases h
  rfl

/-- The actual iso-comma category over two discrete sources is discrete;
its comparison arrows remain part of its original objects. -/
private theorem atlasComma_isDiscrete {A B C : Type*}
    [Category A] [Category B] [Category C] [IsDiscrete A] [IsDiscrete B]
    (L : A ⥤ C) (R : B ⥤ C) : IsDiscrete (IsoComma L R) where
  subsingleton x y := ⟨fun f g => by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> exact Subsingleton.elim _ _⟩
  eq_of_hom f := atlasComma_obj_eq_of_hom L R f

/-- The original atlas-fiber categories are discrete through their
original represented-source morphisms, with every comparison retained. -/
private instance atlasFiber_isDiscrete {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    IsDiscrete ((basedAtlasFiber P rank E).obj a) :=
  atlasComma_isDiscrete ((basedAtlasPointLeg P rank).app a).toFunctor
    ((schemePoint _ (realizationFiberObject P rank E)).app a).toFunctor

/-- The actual universal comma point gives its genuine scheme-point
transformation; its native 2-Yoneda coherence is already constructed. -/
def atlasFrameToFiber {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    (representedScheme (frameScheme P rank E).left).StrongTrans (basedAtlasFiber P rank E) :=
  schemePoint _ (basedAtlasUniversalPoint P rank E)

/-- Every actual frame-scheme morphism is recovered from the corresponding
actual universal two-fiber pullback. -/
theorem atlasFrameToFiber_point {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (representedScheme (frameScheme P rank E).left) U) :
    atlasFiberPoint P rank E (((atlasFrameToFiber P rank E).app (.mk (op U))).toFunctor.obj x) = x.down.as := by
  rcases x with ⟨⟨f⟩⟩
  change atlasFiberPoint P rank E
    (((basedAtlasFiber P rank E).map f.op.toLoc).toFunctor.obj (basedAtlasUniversalPoint P rank E)) = f
  exact (atlasFiberPoint_pullback P rank E (basedAtlasUniversalPoint P rank E) f).trans
    ((congrArg (fun k => f ≫ k) (atlasFiberPoint_universal P rank E)).trans (Category.comp_id f))

/-- The actual scheme-point component is bijective on original comma
objects, with the original frame classifier providing its inverse. -/
private theorem atlasFrameToFiber_obj_bijective {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    Function.Bijective (((atlasFrameToFiber P rank E).app (.mk (op U))).toFunctor.obj) := by
  constructor
  · intro x y h
    apply ULift.ext
    apply Discrete.ext
    exact (atlasFrameToFiber_point P rank E x).symm.trans
      ((congrArg (atlasFiberPoint P rank E) h).trans (atlasFrameToFiber_point P rank E y))
  · intro x
    refine ⟨ULift.up (Discrete.mk (atlasFiberPoint P rank E x)), ?_⟩
    apply atlasFiberPoint_injective P rank E
    exact atlasFrameToFiber_point P rank E _

/-- A bijective original functor between discrete categories is fully
faithful and essentially surjective, with genuine unit and counit. -/
private def atlasDiscreteEquivalence {C D : Type*} [Category C] [Category D]
    [IsDiscrete C] [IsDiscrete D] (F : C ⥤ D) (bijective : Function.Bijective F.obj) : C ≌ D := by
  letI : F.Faithful := ⟨fun {X Y} {f g} _ => Subsingleton.elim f g⟩
  letI : F.Full := ⟨fun {x y} f => ⟨eqToHom (bijective.1 (obj_ext_of_isDiscrete f)), Subsingleton.elim _ _⟩⟩
  letI : F.EssSurj := F.essSurj_of_surj bijective.2
  letI : F.IsEquivalence := {}
  exact F.asEquivalence

/-- The actual scheme-point functor is an equivalence on every test fiber,
using the original comma objects and native basis cancellation. -/
def atlasFrameFiberEquivalence {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Scheme.{u}) :
    Fiber (representedScheme (frameScheme P rank E).left) U ≌ Fiber (basedAtlasFiber P rank E) U :=
  atlasDiscreteEquivalence (((atlasFrameToFiber P rank E).app (.mk (op U))).toFunctor)
    (atlasFrameToFiber_obj_bijective P rank E)

/-- The genuine frame-scheme point transformation is the forward arrow
of the constructed equivalence of all-scheme pseudofunctors. -/
def atlasFrameEquivalence {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    Bicategory.Equivalence (representedScheme (frameScheme P rank E).left) (basedAtlasFiber P rank E) :=
  SchemeDescent.PseudofunctorEquivalenceOfFibers.equivalence (atlasFrameToFiber P rank E)
    (fun a => atlasFrameFiberEquivalence P rank E a.as.unop) (fun _ => Iso.refl _)

/-- The constructed equivalence's forward arrow retains exactly the
original frame-scheme point transformation. -/
@[simp] theorem atlasFrameEquivalence_hom {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : (atlasFrameEquivalence P rank E).hom = atlasFrameToFiber P rank E := rfl

/-- Parallel represented-target arrows are equal in their actual lifted
category, before specializing their sources to composite atlas functors. -/
private theorem atlasRepresented_hom_ext (X : Scheme.{u})
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) {x y : (representedScheme X).obj a}
    (f g : x ⟶ y) : f = g :=
  @Subsingleton.elim (x.down ⟶ y.down) inferInstance f g

/-- The universal comma point keeps the original frame projection,
so the constructed equivalence lies over the original test scheme. -/
def atlasFrameEquivalence_over {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : TransIso
    ((atlasFrameEquivalence P rank E).hom ≫ twoFiberProjection₂ (basedAtlasPointLeg P rank)
      (schemePoint _ (realizationFiberObject P rank E)))
    (representedSchemeMap (frameScheme P rank E).hom) := by
  apply Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      change x.down.as ≫ (basedAtlasUniversalPoint P rank E).obj.right.down.as =
        x.down.as ≫ (frameScheme P rank E).hom
      rw [basedAtlasUniversalPoint_right])) (by
        intros
        exact atlasRepresented_hom_ext T a _ _))) ?_
  intro a c f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  exact atlasRepresented_hom_ext T c _ _

/-- The actual two-fiber of the universal based realization over E is
represented by the actual frame scheme with its original projection to T. -/
@[simps! total projection]
def basedAtlasFrameRepresentationAux {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    SchemeRepresentationOver
      (twoFiberProduct (schemePoint _ (realizationFiberObject P rank (basedUniversal P rank)))
        (schemePoint _ (realizationFiberObject P rank E)))
      (twoFiberProjection₂ (schemePoint _ (realizationFiberObject P rank (basedUniversal P rank)))
        (schemePoint _ (realizationFiberObject P rank E))) where
  total := (frameScheme P rank E).left
  projection := (frameScheme P rank E).hom
  equivalence := atlasFrameEquivalence P rank E
  over := atlasFrameEquivalence_over P rank E

end
end SHIGURE.RealizationFamilies.Quotient
