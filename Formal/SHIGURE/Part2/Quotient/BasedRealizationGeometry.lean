import Formal.SHIGURE.Part2.Quotient.FrameTorsors
import Formal.SHIGURE.Part2.Quotient.MarkedFrameActions
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Order.Hom.Set

/-! # Based realization schemes and their actual frame coefficients

The equal-rank marked scheme is affine because its increasing basis-column
chart index is unique. Changing the native free generating frame gives
its actual right frame-group action and the primitive-operation formula
of equation (6.4). The frame coefficient map uses the universal frame of
the actual representing frame scheme.

## Implementation notes

The marked scheme and its all-scheme representing bijection retain the
original coefficient map and the actual sheaf operations. Native scheme
actions are transported from the proven marking action, while chosen
frames and their pullbacks are compared through the sheaf pullback API.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The affine scheme X_n of based realizations, obtained from the
already constructed equal-rank marked scheme; its affineness is proved. -/
def basedScheme : Scheme.{u} := Marked.markedScheme P rank rank

/-- The structural coefficient map of the based-realization scheme. -/
def basedSchemeBase : basedScheme P rank ⟶ Spec (CommRingCat.of k) :=
  Marked.markedSchemeBase P rank rank

/-- Equal-rank markings give a single global basis chart, so X_n is affine. -/
theorem basedScheme_isAffine : IsAffine (basedScheme P rank) := by
  classical
  let I : Marked.ChartIndex (sig := sig) rank rank := fun s => (OrderIso.refl (Fin (rank s))).toOrderEmbedding
  have unique (J : Marked.ChartIndex (sig := sig) rank rank) : J = I := by
    funext s
    apply OrderEmbedding.range_inj.mp
    rw [Set.range_eq_univ.mpr (Finite.surjective_of_injective (J s).injective),
      Set.range_eq_univ.mpr (Finite.surjective_of_injective (I s).injective)]
  let f := Marked.chartInclusion P rank rank I
  haveI : IsOpenImmersion f :=
    inferInstanceAs (IsOpenImmersion ((Marked.markedGlueData P rank rank).ι I))
  haveI : Surjective f := by
    refine ⟨fun x => ?_⟩
    obtain ⟨J, y, hy⟩ := (Marked.markedGlueData P rank rank).ι_jointly_surjective x
    have hj := unique J
    subst J
    exact ⟨y, hy⟩
  haveI : IsIso f := (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨inferInstance, inferInstance⟩
  haveI : IsAffine (Marked.chartScheme P rank rank I) := by
    change IsAffine (Spec (CommRingCat.of (Marked.ChartRing rank I P)))
    infer_instance
  exact IsAffine.of_isIso (inv f)

/-- Equation (6.4) gives a right action on the actual Law quotient scheme;
its right-action laws and preservation of the residual ideal must be proved. -/
def basedAction : RightSchemeAction (frameGroup (k := k) (sig := sig) rank)
    (Over.mk (basedSchemeBase P rank)) := markedFrameAction P rank rank

/-- Change a basis by precomposing its free coordinates with g, so the
frame action is the right action b · g = b ∘ g of Theorem 6.7. -/
def changeBasedFrame {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b)
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (rank s))) :
    Marked.SchemeBasedRealization P rank b where
  realization := E.realization
  basis s := g s ≪≫ E.basis s

/-- Select either actual primitive sheaf operation with its declared arity. -/
def primitiveSheafMap {T : Scheme.{u}} (A : SchemeTensorStructure T sig)
    (e : Marked.PrimitiveSymbol sig) :
    tensorModules A.carrier (Marked.primitiveArity e).inputs ⟶ A.carrier (Marked.primitiveArity e).output :=
  match e with
  | .inl primitiveName => A.total primitiveName
  | .inr q => A.quantity q

/-- Read the actual primitive map in a chosen frame; its source is the
ordered tensor product of free carrier sheaves, including empty input. -/
def primitiveInFrame {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b) (e : Marked.PrimitiveSymbol sig) :
    tensorModules (fun s => Marked.freeModuleSheaf T (rank s)) (Marked.primitiveArity e).inputs ⟶
      Marked.freeModuleSheaf T (rank (Marked.primitiveArity e).output) :=
  tensorModulesMap (fun s => (E.basis s).hom) (Marked.primitiveArity e).inputs ≫
    primitiveSheafMap E.realization.obj e ≫ (E.basis (Marked.primitiveArity e).output).inv

omit [Finite sig.SortType] in
/-- Equation (6.4): the output changes inversely and each ordered input
changes forwards. No finite-operation-family assumption is added. -/
theorem primitiveInFrame_changeBasedFrame {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : Marked.SchemeBasedRealization P rank b)
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (rank s))) (e : Marked.PrimitiveSymbol sig) :
    primitiveInFrame P rank (changeBasedFrame P rank E g) e =
      tensorModulesMap (fun s => (g s).hom) (Marked.primitiveArity e).inputs ≫
        primitiveInFrame P rank E e ≫ (g (Marked.primitiveArity e).output).inv := by
  dsimp only [primitiveInFrame, changeBasedFrame, Iso.trans_hom, Iso.trans_inv]
  rw [tensorModulesMap_comp]
  simp only [Category.assoc]

/-- Every actual basis is a surjective marking on its unchanged sheaf realization. -/
def basedMarkedRealization {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b) : Marked.SchemeMarkedRealization P rank rank b :=
  ⟨⟨E.realization, fun s => (E.basis s).hom⟩, fun s => by
    change Epi (E.basis s).hom
    infer_instance⟩

/-- The coefficient point of an actual based realization, obtained from
the AC-10 representing map of its basis marking.
Implementation notes: the inverse representing equivalence is kept opaque
so action diagrams use the isomorphism and pullback APIs below. -/
@[irreducible] def basedPoint {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b) : Over.mk b ⟶ Over.mk (basedSchemeBase P rank) :=
  (Marked.markedSchemePointEquiv P rank rank T b).symm
    (Marked.markClass P rank rank (basedMarkedRealization P rank E))

/-- Isomorphic actual marked realizations give the same coefficient point. -/
theorem basedPoint_eq_of_markedIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E F : Marked.SchemeBasedRealization P rank b)
    (i : basedMarkedRealization P rank E ≅ basedMarkedRealization P rank F) :
    basedPoint P rank E = basedPoint P rank F := by
  unfold basedPoint
  exact congrArg (fun q => (Marked.markedSchemePointEquiv P rank rank T b).symm ((equivShrink _).toFun q))
    (Quotient.sound (show IsIsomorphic _ _ from ⟨i⟩))

/-- A chosen basis pulls back along the actual free-sheaf comparison and the actual carrier pullback. -/
def basedRealizationPullback {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b) (f : U ⟶ T) :
    Marked.SchemeBasedRealization P rank (f ≫ b) where
  realization := (schemeRealizationPullback P rank b f).obj E.realization
  basis s := (freeModuleSheafPullbackIso f (rank s)).symm ≪≫
    (Scheme.Modules.pullback f).mapIso (E.basis s)

omit [Finite sig.SortType] in
/-- The based marked realization agrees with its actual scheme pullback. -/
private theorem basedMarkedRealization_pullback {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b) (f : U ⟶ T) :
    basedMarkedRealization P rank (basedRealizationPullback P rank E f) =
      (Marked.schemeMarkedPullback P rank rank f b).obj (basedMarkedRealization P rank E) := by
  apply ObjectProperty.FullSubcategory.ext
  rfl

/-- The inverse representing bijections commute with a natural point map, abstractly. -/
private theorem equivSymm_natural {A B Z W : Type*} (e : A ≃ Z) (d : B ≃ W)
    (f : A → B) (r : Z → W) (hn : ∀ x, d (f x) = r (e x)) (z : Z) :
    f (e.symm z) = d.symm (r z) := by
  apply d.injective
  rw [hn, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Pulling back the actual realization and its actual basis pulls back its coefficient point. -/
theorem basedPoint_pullback {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b) (f : U ⟶ T) :
    (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ basedPoint P rank E =
      basedPoint P rank (basedRealizationPullback P rank E f) := by
  unfold basedPoint
  have hc : Marked.markPullback P rank rank f b
      (Marked.markClass P rank rank (basedMarkedRealization P rank E)) =
      Marked.markClass P rank rank (basedMarkedRealization P rank (basedRealizationPullback P rank E f)) := by
    rw [basedMarkedRealization_pullback]
    let A := basedMarkedRealization P rank E
    let F := Marked.schemeMarkedPullback P rank rank f b
    let qmap : Quotient (isIsomorphicSetoid (Marked.SchemeMarkedRealization P rank rank b)) →
        Quotient (isIsomorphicSetoid (Marked.SchemeMarkedRealization P rank rank (f ≫ b))) :=
      Quotient.map F.obj (fun _ _ h => ⟨F.mapIso h.some⟩)
    exact congrArg (fun q => (equivShrink _).toFun (qmap q))
      ((equivShrink _).left_inv (Quotient.mk _ A))
  exact (equivSymm_natural
    (Marked.markedSchemePointEquiv P rank rank T b)
    (Marked.markedSchemePointEquiv P rank rank U (f ≫ b))
    (fun x => (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ x)
    (Marked.markPullback P rank rank f b)
    (Marked.markedSchemePointEquiv_natural P rank rank f b)
    (Marked.markClass P rank rank (basedMarkedRealization P rank E))).trans
      (congrArg (Marked.markedSchemePointEquiv P rank rank U (f ≫ b)).symm hc)

/-- A family of free-sheaf automorphisms gives the corresponding actual
GL-product point on the test scheme. -/
def frameGroupPoint {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (rank s))) :
    Over.mk b ⟶ (frameGroup (k := k) (sig := sig) rank).X :=
  (frameGroupPoints rank (Over.mk b)).symm (fun s => freeSheafAutomorphismEquiv T (rank s) (g s))

/-- The scheme action is the right basis action whose coefficient formula
is given above; this fixes the action independently of a quotient equivalence. -/
theorem basedAction_onFrames {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization P rank b)
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (rank s))) :
    CategoryTheory.CartesianMonoidalCategory.lift (basedPoint P rank E) (frameGroupPoint rank b g) ≫
      (basedAction P rank).action = basedPoint P rank (changeBasedFrame P rank E g) := by
  unfold basedPoint
  let A : Marked.SchemeMarkedRealization P rank rank b :=
    ⟨⟨E.realization, fun s => (E.basis s).hom⟩, fun s => by
      change Epi (E.basis s).hom
      infer_instance⟩
  exact markedFrameAction_onMarkings P rank rank b A g

/-- The universal based coefficient operations transform by inverse output
and forward input changes, including nullary operations. This equality is
stated intrinsically as preservation of the transported sheaf realization. -/
def basedUniversal : SchemeRealization P rank (basedSchemeBase P rank) :=
  (Marked.universalMarked P rank rank).obj.realization

/-- All universal equal-rank markings are genuine basis isomorphisms. -/
theorem basedUniversal_basis (s : sig.SortType) :
    IsIso ((Marked.universalMarked P rank rank).obj.marking s) := by
  let A := Marked.universalMarked P rank rank
  haveI : Epi (A.obj.marking s) := A.property s
  exact MinimalScheme.isIso_of_epi_of_finiteLocallyFreeOfRank _
    (Marked.freeModuleSheaf_finiteLocallyFreeOfRank _ (rank s))
    (A.obj.realization.property.1 s)

/-- A frame on a test scheme is an actual based pullback realization. -/
def basedFrameRealization {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (a : Frames P rank E f) :
    Marked.SchemeBasedRealization P rank (f ≫ b) where
  realization := (schemeRealizationPullback P rank b f).obj E
  basis := a

/-- Equality transport of the coefficient map leaves the actual primitive data and bases unchanged. -/
def basedRealizationBaseCongr {T : Scheme.{u}} {b c : T ⟶ Spec (CommRingCat.of k)}
    (h : b = c) (E : Marked.SchemeBasedRealization P rank b) :
    Marked.SchemeBasedRealization P rank c where
  realization := ⟨E.realization.obj, h ▸ E.realization.property⟩
  basis := E.basis

/-- The underlying coefficient morphism is unchanged by equality transport of its written base map. -/
theorem basedPoint_baseCongr {T : Scheme.{u}} {b c : T ⟶ Spec (CommRingCat.of k)}
    (h : b = c) (E : Marked.SchemeBasedRealization P rank b) :
    (basedPoint P rank (basedRealizationBaseCongr P rank h E)).left = (basedPoint P rank E).left := by
  subst c
  rfl

/-- Composition of actual realization pullbacks and actual frames preserves the coefficient point. -/
theorem basedFrameRealization_pullback_point {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (a : Frames P rank E f) (g : V ⟶ U) :
    (basedPoint P rank (basedRealizationPullback P rank (basedFrameRealization P rank E f a) g)).left =
      (basedPoint P rank (basedFrameRealization P rank E (g ≫ f) (pullFrames P rank E f g a))).left := by
  let B := basedRealizationPullback P rank (basedFrameRealization P rank E f a) g
  let B' := basedRealizationBaseCongr P rank (Category.assoc g f b).symm B
  let D := basedFrameRealization P rank E (g ≫ f) (pullFrames P rank E f g a)
  let A := (schemeRealizationToQuasiCoherent P rank b).obj E
  let i := (ObjectProperty.ι (fun C : SchemeTensorStructure V sig =>
    ∀ s, IsQuasiCoherentModule (C.carrier s))).mapIso ((schemeStructurePullbackComp f g).app A)
  have e : basedMarkedRealization P rank B' ≅ basedMarkedRealization P rank D :=
    Marked.schemeMarkedIsoMk P rank rank _ _ i (fun s => by
      change ((freeModuleSheafPullbackIso g (rank s)).inv ≫
        (Scheme.Modules.pullback g).map (a s).hom) ≫
        (Scheme.Modules.pullbackComp g f).hom.app (E.obj.carrier s) =
          (freeModuleSheafPullbackIso g (rank s)).inv ≫
            (Scheme.Modules.pullback g).map (a s).hom ≫
              (Scheme.Modules.pullbackComp g f).hom.app (E.obj.carrier s)
      exact Category.assoc _ _ _)
  exact (basedPoint_baseCongr P rank (Category.assoc g f b).symm B).symm.trans
    (congrArg (fun q => q.left) (basedPoint_eq_of_markedIso P rank B' D e))

/-- Equal test morphisms yield the same actual framed coefficient point,
with the canonical module pullback comparison on the chosen frame. -/
theorem basedFrameRealization_congr_point {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    {f g : U ⟶ T} (h : f = g) (a : Frames P rank E f) :
    (basedPoint P rank (basedFrameRealization P rank E f a)).left =
      (basedPoint P rank (basedFrameRealization P rank E g
        (fun s => a s ≪≫ (Scheme.Modules.pullbackCongr h).app (E.obj.carrier s)))).left := by
  subst g
  have ha : (fun s => a s ≪≫ (Scheme.Modules.pullbackCongr (rfl : f = f)).app
      (E.obj.carrier s)) = a := by
    funext s
    exact Iso.trans_refl _
  rw [ha]

/-- Reading primitive coefficients in the universal frame gives the right
coefficient map, constructed from the actual sheaf operations.
Implementation notes: its native test-morphism values are provided by
`frameCoefficientMap_points`, keeping chosen universal data out of diagram checking. -/
@[irreducible] def frameCoefficientMap {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    (frameTorsor P rank E).totalOverBase ⟶ Over.mk (basedSchemeBase P rank) :=
  basedPoint P rank (basedFrameRealization P rank E (frameScheme P rank E).hom
    (framePointOverEquiv P rank E (frameScheme P rank E) (𝟙 _)))


/-- The coefficient map on every actual frame-scheme point reads the primitive maps in exactly that frame. -/
theorem frameCoefficientMap_points {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Over T) (x : U ⟶ frameScheme P rank E) :
    x.left ≫ (frameCoefficientMap P rank E).left =
      (basedPoint P rank (basedFrameRealization P rank E U.hom (framePointOverEquiv P rank E U x))).left := by
  unfold frameCoefficientMap
  let F := frameScheme P rank E
  let a := framePointOverEquiv P rank E F (𝟙 F)
  have h₁ := congrArg (fun q => q.left)
    (basedPoint_pullback P rank (basedFrameRealization P rank E F.hom a) x.left)
  have h₂ := basedFrameRealization_pullback_point P rank E F.hom a x.left
  have h₃ := basedFrameRealization_congr_point P rank E (Over.w x) (pullFrames P rank E F.hom x.left a)
  have h₄ := framePointOverEquiv_natural P rank E x (𝟙 F)
  rw [Category.comp_id] at h₄
  exact h₁.trans (h₂.trans (h₃.trans
    (congrArg (fun q => (basedPoint P rank (basedFrameRealization P rank E U.hom q)).left) h₄.symm)))
/-- Restriction of a native action can be tested on all schemes over its intermediate base. -/
private theorem equivariant_from_relative_points {S T : Scheme.{u}} (b : T ⟶ S)
    (G : Grp (Over S)) (X : Over T) (a : RightSchemeAction (groupBaseChange G b) X)
    (Y : Over S) (c : RightSchemeAction G Y) (h : (Over.map b).obj X ⟶ Y)
    (test : ∀ (U : Over T) (x : U ⟶ X) (g : U ⟶ (groupBaseChange G b).X),
      CartesianMonoidalCategory.lift ((Over.map b).map x ≫ h) (groupBaseChangePoints G b U g) ≫ c.action =
        (Over.map b).map (CartesianMonoidalCategory.lift x g ≫ a.action) ≫ h) :
    (h ⊗ₘ 𝟙 G.X) ≫ c.action = (actionOverOriginalBase b G X a).action ≫ h := by
  let R := (Over.map b).obj X
  let Z := R ⊗ G.X
  let p := CartesianMonoidalCategory.fst R G.X
  let q := CartesianMonoidalCategory.snd R G.X
  let U : Over T := Over.mk (p.left ≫ X.hom)
  let x : U ⟶ X := Over.homMk p.left rfl
  let q' : (Over.map b).obj U ⟶ G.X := Over.homMk q.left (by
    change q.left ≫ G.X.hom = (p.left ≫ X.hom) ≫ b
    exact (Over.w q).trans ((Over.w p).symm.trans (Category.assoc p.left X.hom b).symm))
  let g := (groupBaseChangePoints G b U).symm q'
  let t := CartesianMonoidalCategory.lift ((Over.map b).map x) (groupBaseChangePoints G b U g)
  have ht : t.left = 𝟙 Z.left := by
    dsimp only [t, g]
    rw [Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · simp only [Over.lift_left, pullback.lift_fst]
      rfl
    · simp only [Over.lift_left, pullback.lift_snd]
      rfl
  haveI : IsIso (t.left : Z.left ⟶ Z.left) := by
    rw [ht]
    exact inferInstanceAs (IsIso (𝟙 Z.left : Z.left ⟶ Z.left))
  haveI : IsIso ((Over.forget S).map t) := inferInstanceAs (IsIso (t.left : Z.left ⟶ Z.left))
  haveI : IsIso t := isIso_of_reflects_iso t (Over.forget S)
  apply (cancel_epi t).mp
  calc
    _ = CartesianMonoidalCategory.lift ((Over.map b).map x ≫ h) (groupBaseChangePoints G b U g) ≫ c.action := by
      change (CartesianMonoidalCategory.lift _ _ ≫ (h ⊗ₘ 𝟙 G.X) ≫ c.action) = _
      rw [CartesianMonoidalCategory.lift_map_assoc, Category.comp_id]
    _ = (Over.map b).map (CartesianMonoidalCategory.lift x g ≫ a.action) ≫ h := test U x g
    _ = _ := by
      rw [← Category.assoc]
      change _ = (CartesianMonoidalCategory.lift ((Over.map b).map x)
        (groupBaseChangePoints G b U g) ≫ (actionOverOriginalBase b G X a).action) ≫ h
      exact congrArg (fun q : (Over.map b).obj U ⟶ (Over.map b).obj X => q ≫ h)
        (actionOverOriginalBase_points b G X a U x g).symm

/-- The frame-group point comparison commutes with base change. -/
private theorem frameGroupPoint_baseChange {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (U : Over T)
    (g : U ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X) :
    frameGroupPoint rank (U.hom ≫ b)
      (fun s => (freeSheafAutomorphismEquiv U.left (rank s)).symm
        (frameGroupBaseChangePointsMulEquiv rank b U g s)) =
      groupBaseChangePoints (frameGroup (k := k) (sig := sig) rank) b U g := by
  apply (frameGroupPoints rank (Over.mk (U.hom ≫ b))).injective
  change (frameGroupPoints rank (Over.mk (U.hom ≫ b)))
    ((frameGroupPoints rank (Over.mk (U.hom ≫ b))).symm _) = _
  rw [Equiv.apply_symm_apply]
  funext s
  exact (freeSheafAutomorphismEquiv U.left (rank s)).apply_symm_apply _

/-- The frame coefficient map satisfies the right action of equation (6.4)
on all native test points, and hence on the actual scheme product. -/
theorem frameCoefficientMap_equivariant {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (frameCoefficientMap P rank E ⊗ₘ 𝟙 (frameGroup (k := k) (sig := sig) rank).X) ≫
        (basedAction P rank).action =
      (frameTorsor P rank E).actionOverBase.action ≫ frameCoefficientMap P rank E := by
  unfold RightTorsor.actionOverBase
  apply equivariant_from_relative_points b (frameGroup (k := k) (sig := sig) rank)
    (frameScheme P rank E) (frameAction P rank E)
    (Over.mk (basedSchemeBase P rank)) (basedAction P rank) (frameCoefficientMap P rank E)
  intro U x g
  let m := frameGroupBaseChangePointsMulEquiv rank b U g
  let ga := fun s => (freeSheafAutomorphismEquiv U.left (rank s)).symm (m s)
  let B := basedFrameRealization P rank E U.hom (framePointOverEquiv P rank E U x)
  have hp := frameCoefficientMap_points P rank E U x
  have hg := frameGroupPoint_baseChange (k := k) (sig := sig) rank b U g
  have hlift :
      (CartesianMonoidalCategory.lift ((Over.map b).map x ≫ frameCoefficientMap P rank E)
        (groupBaseChangePoints (frameGroup (k := k) (sig := sig) rank) b U g)).left =
      (CartesianMonoidalCategory.lift (basedPoint P rank B) (frameGroupPoint rank (U.hom ≫ b) ga)).left := by
    apply pullback.hom_ext
    · simp only [Over.lift_left, pullback.lift_fst]
      exact hp
    · simp only [Over.lift_left, pullback.lift_snd]
      exact (congrArg (fun q => q.left) hg).symm
  have hact := (congrArg (framePointOverEquiv P rank E U)
    (frameAction_points P rank E U x g)).trans (framePointAction_frames P rank E U x g)
  apply Over.OverMorphism.ext
  calc
    _ = (CartesianMonoidalCategory.lift (basedPoint P rank B) (frameGroupPoint rank (U.hom ≫ b) ga)).left ≫
        (basedAction P rank).action.left := congrArg (fun q => q ≫ (basedAction P rank).action.left) hlift
    _ = (basedPoint P rank (changeBasedFrame P rank B ga)).left :=
      congrArg (fun q => q.left) (basedAction_onFrames P rank B ga)
    _ = (basedPoint P rank (basedFrameRealization P rank E U.hom
        (framePointOverEquiv P rank E U (CartesianMonoidalCategory.lift x g ≫ (frameAction P rank E).action)))).left :=
      (congrArg (fun a => (basedPoint P rank (basedFrameRealization P rank E U.hom a)).left) hact).symm
    _ = _ := (frameCoefficientMap_points P rank E U
      (CartesianMonoidalCategory.lift x g ≫ (frameAction P rank E).action)).symm


end
end SHIGURE.RealizationFamilies.Quotient
