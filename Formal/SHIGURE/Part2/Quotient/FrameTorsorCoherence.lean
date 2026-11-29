import Formal.SHIGURE.Part2.Quotient.FrameTorsorPullback

/-! # Coherence of the actual frame-torsor base change

Canonical module pullback unit and composition comparisons induce the
unit and composition diagrams for the actual frame schemes of Theorem 6.7.

## Implementation notes
Changing a written coefficient base map uses equality transport explicitly.
The frame projection is the actual fiber-product projection, so the final
coherence diagrams can be used for the forward pseudonatural transformation.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory

noncomputable section
universe u
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- Equality transport of the coefficient map gives the canonical equality
transport of the chosen representing frame schemes. -/
def frameSchemeBaseMapCongrIso [Finite sig.SortType]
    {T : Scheme.{u}} {b c : T ⟶ Spec (CommRingCat.of k)} (h : b = c)
    (E : SchemeRealization P rank b) :
    frameScheme P rank E ≅
      frameScheme P rank ((schemeRealizationBaseMapCongr P rank h).functor.obj E) := by
  subst c
  exact Iso.refl _

/-- Equality transport on frame schemes reads the equality transport on the actual carriers. -/
theorem frameSchemeBaseMapCongrIso_points [Finite sig.SortType]
    {T : Scheme.{u}} {b c : T ⟶ Spec (CommRingCat.of k)} (h : b = c)
    (E : SchemeRealization P rank b) (V : Over T) (x : V ⟶ frameScheme P rank E) :
    framePointOverEquiv P rank ((schemeRealizationBaseMapCongr P rank h).functor.obj E) V
      (x ≫ (frameSchemeBaseMapCongrIso P rank h E).hom) =
    fun s => framePointOverEquiv P rank E V x s ≪≫
      (Scheme.Modules.pullback V.hom).mapIso
        (schemeTensorCarrierIso (((schemeRealizationBaseMapCongrForgetIso P rank h).app E).symm) s) := by
  subst c
  dsimp only [frameSchemeBaseMapCongrIso, schemeRealizationBaseMapCongr,
    schemeRealizationBaseMapCongrForgetIso, schemeTensorCarrierIso,
    CategoryTheory.Equivalence.refl, Functor.id_obj]
  simp only [Iso.refl_hom, Category.comp_id]
  funext s
  apply Iso.ext
  change (framePointOverEquiv P rank E V x s).hom =
    (framePointOverEquiv P rank E V x s).hom ≫ (Scheme.Modules.pullback V.hom).map (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Equality transport of a test structural map transports its actual module frame. -/
theorem framePointOverEquiv_cast [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) {f g : V ⟶ T} (h : f = g)
    (x : Over.mk f ⟶ frameScheme P rank E) :
    framePointOverEquiv P rank E (Over.mk g) (Over.homMk x.left ((Over.w x).trans h)) =
      fun s => framePointOverEquiv P rank E (Over.mk f) x s ≪≫
        (Scheme.Modules.pullbackCongr h).app (E.obj.carrier s) := by
  subst g
  have hx : (Over.homMk x.left ((Over.w x).trans rfl) : Over.mk f ⟶ frameScheme P rank E) = x :=
    Over.OverMorphism.ext rfl
  rw [hx]
  funext s
  exact (Iso.trans_refl _).symm

/-- Projection of the canonically identified frame scheme to the original frame scheme. -/
def frameProjection [Finite sig.SortType]
    {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) :
    (Over.map f).obj (frameScheme P rank ((schemeRealizationPullback P rank b f).obj E)) ⟶
      frameScheme P rank E :=
  schemeOverBaseChangePoints (frameScheme P rank E) f
    (frameScheme P rank ((schemeRealizationPullback P rank b f).obj E))
    (frameSchemePullbackIso P rank E f).hom

/-- The projected frame on every test scheme is its canonical carrier comparison. -/
theorem frameProjection_points [Finite sig.SortType]
    {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (V : Over U)
    (x : V ⟶ frameScheme P rank ((schemeRealizationPullback P rank b f).obj E)) :
    framePointOverEquiv P rank E ((Over.map f).obj V)
      ((Over.map f).map x ≫ frameProjection P rank E f) =
    pullbackFramesEquiv P rank E f V
      (framePointOverEquiv P rank ((schemeRealizationPullback P rank b f).obj E) V x) := by
  have h := schemeOverBaseChangePoints_natural (frameScheme P rank E) f x
    (frameSchemePullbackIso P rank E f).hom
  exact (congrArg (framePointOverEquiv P rank E ((Over.map f).obj V)) h.symm).trans
    (frameSchemePullbackIso_points P rank E f V x)

/-- Evaluation API for the carrier map of actual frame transport. -/
private theorem mapFrames_hom {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) (f : U ⟶ T)
    (a : Frames P rank E f) (s : sig.SortType) :
    (mapFrames P rank e f a s).hom =
      (a s).hom ≫ (Scheme.Modules.pullback f).map (e.hom.hom.onSort s) := rfl

/-- Abstract cancellation by one comparison isomorphism. -/
private theorem cancel_iso_inv {C : Type*} [Category C] {A B Z : C}
    (i : A ≅ B) (x : B ⟶ Z) (y : A ⟶ Z) (h : i.hom ≫ x = y) : x = i.inv ≫ y := by
  rw [← h]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The canonical module pullback unit agrees with the composite-map comparison. -/
private theorem module_pullbackComp_id {T U : Scheme.{u}} (f : U ⟶ T) (M : T.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId T).hom.app M) =
      (Scheme.Modules.pullbackComp f (𝟙 T)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app M := by
  have hc := congrArg (fun a => a.app M) (Scheme.Modules.pseudofunctor_left_unitality f)
  change (Scheme.Modules.pullbackComp f (𝟙 T)).inv.app M ≫
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId T).hom.app M) =
    (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app M at hc
  exact cancel_iso_inv ((Scheme.Modules.pullbackComp f (𝟙 T)).app M).symm _ _ hc

/-- The actual realization unit comparison reads the canonical module unit
once the equality transport of its coefficient map is canceled. -/
private theorem realizationPullbackId_onSort {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (E : SchemeRealization P rank b) (s : sig.SortType) :
    ((schemeRealizationBaseMapCongrForgetIso P rank (Category.id_comp b)).app
      ((schemeRealizationPullback P rank b (𝟙 T)).obj E)).inv.onSort s ≫
      ((schemeRealizationPullbackId P rank b).app E).hom.hom.onSort s =
    (Scheme.Modules.pullbackId T).hom.app (E.obj.carrier s) := by
  let C := (schemeRealizationBaseMapCongrForgetIso P rank (Category.id_comp b)).app
    ((schemeRealizationPullback P rank b (𝟙 T)).obj E)
  change C.inv.onSort s ≫ (C.hom.onSort s ≫
    (Scheme.Modules.pullbackId T).hom.app (E.obj.carrier s)) = _
  have h := congrArg (fun m => SchemeTensorStructure.Hom.onSort m s) C.inv_hom_id
  change C.inv.onSort s ≫ C.hom.onSort s = 𝟙 _ at h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- The actual realization composition comparison reads the canonical
module composition after canceling its coefficient-map equality transport. -/
private theorem realizationPullbackComp_onSort {T U V : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (E : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) (s : sig.SortType) :
    ((schemeRealizationBaseMapCongrForgetIso P rank (Category.assoc g f b).symm).app
      ((schemeRealizationPullback P rank (f ≫ b) g).obj
        ((schemeRealizationPullback P rank b f).obj E))).inv.onSort s ≫
      ((schemeRealizationPullbackComp P rank b f g).app E).hom.hom.onSort s =
    (Scheme.Modules.pullbackComp g f).hom.app (E.obj.carrier s) := by
  let C := (schemeRealizationBaseMapCongrForgetIso P rank (Category.assoc g f b).symm).app
    ((schemeRealizationPullback P rank (f ≫ b) g).obj ((schemeRealizationPullback P rank b f).obj E))
  change C.inv.onSort s ≫ (C.hom.onSort s ≫
    (Scheme.Modules.pullbackComp g f).hom.app (E.obj.carrier s)) = _
  have h := congrArg (fun m => SchemeTensorStructure.Hom.onSort m s) C.inv_hom_id
  change C.inv.onSort s ≫ C.hom.onSort s = 𝟙 _ at h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- The actual frame projection reads the original fiber-product projection. -/
theorem frameProjection_left [Finite sig.SortType]
    {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) :
    (frameProjection P rank E f).left =
      (frameSchemePullbackIso P rank E f).hom.left ≫ pullback.fst (frameScheme P rank E).hom f := rfl

/-- Unit coherence of the frame-torsor projection, with its coefficient-map
transport explicit and its module pullback unit generated canonically. -/
theorem frameProjection_id [Finite sig.SortType]
    {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) (E : SchemeRealization P rank b) :
    (frameProjection P rank E (𝟙 T)).left =
      (frameSchemeBaseMapCongrIso P rank (Category.id_comp b)
        ((schemeRealizationPullback P rank b (𝟙 T)).obj E)).hom.left ≫
      (frameSchemeIsoOfRealizationIso P rank ((schemeRealizationPullbackId P rank b).app E)).hom.left := by
  let B := (schemeRealizationPullback P rank b (𝟙 T)).obj E
  let X := frameScheme P rank B
  let V : Over T := Over.mk X.hom
  let x : V ⟶ X := Over.homMk (𝟙 X.left) (Category.id_comp X.hom)
  let e := (schemeRealizationPullbackId P rank b).app E
  let c := frameSchemeBaseMapCongrIso P rank (Category.id_comp b) B
  let i := frameSchemeIsoOfRealizationIso P rank e
  let q := (Over.map (𝟙 T)).map x ≫ frameProjection P rank E (𝟙 T)
  let q' : V ⟶ frameScheme P rank E :=
    Over.homMk q.left ((Over.w q).trans (Category.comp_id V.hom))
  let r : V ⟶ frameScheme P rank E := (x ≫ c.hom) ≫ i.hom
  have hp := frameProjection_points P rank E (𝟙 T) V x
  change framePointOverEquiv P rank E (Over.mk (V.hom ≫ 𝟙 T)) q = _ at hp
  have hq := framePointOverEquiv_cast P rank E (Category.comp_id V.hom) q
  change framePointOverEquiv P rank E V q' =
    (fun s => framePointOverEquiv P rank E (Over.mk (V.hom ≫ 𝟙 T)) q s ≪≫
      (Scheme.Modules.pullbackCongr (Category.comp_id V.hom)).app (E.obj.carrier s)) at hq
  rw [hp] at hq
  have hr := frameSchemeIsoOfRealizationIso_points P rank e V (x ≫ c.hom)
  have hc := frameSchemeBaseMapCongrIso_points P rank (Category.id_comp b) B V x
  dsimp only [Functor.comp_obj, Functor.id_obj, c, B] at hr
  dsimp only [B] at hc
  have hr := hr.trans (congrArg (mapFrames P rank e V.hom) hc)
  have hqr : q' = r := by
    apply (framePointOverEquiv P rank E V).injective
    dsimp only [r, i, c, B, Functor.comp_obj, Functor.id_obj]
    refine hq.trans (Eq.trans ?_ hr.symm)
    funext s
    apply Iso.ext
    simp only [pullbackFramesEquiv_apply, mapFrames_hom, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc]
    change (framePointOverEquiv P rank ((schemeRealizationPullback P rank b (𝟙 T)).obj E) V x s).hom ≫
        (Scheme.Modules.pullbackComp V.hom (𝟙 T)).hom.app (E.obj.carrier s) ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id V.hom)).hom.app (E.obj.carrier s) =
      (framePointOverEquiv P rank ((schemeRealizationPullback P rank b (𝟙 T)).obj E) V x s).hom ≫
        (Scheme.Modules.pullback V.hom).map
          (((schemeRealizationBaseMapCongrForgetIso P rank (Category.id_comp b)).app B).inv.onSort s) ≫
        (Scheme.Modules.pullback V.hom).map (e.hom.hom.onSort s)
    rw [← Functor.map_comp, realizationPullbackId_onSort]
    exact congrArg ((framePointOverEquiv P rank ((schemeRealizationPullback P rank b (𝟙 T)).obj E) V x s).hom ≫ ·)
      (module_pullbackComp_id V.hom (E.obj.carrier s)).symm
  have hleft := congrArg (fun t : V ⟶ frameScheme P rank E => t.left) hqr
  change (𝟙 X.left ≫ (frameProjection P rank E (𝟙 T)).left) =
    (𝟙 X.left ≫ c.hom.left) ≫ i.hom.left at hleft
  simpa only [Category.id_comp] using hleft

/-- Canonical module composition followed by reassociation agrees with
first composing the inner pullbacks; this is the module pseudofunctor associativity law. -/
private theorem module_pullbackComp_assoc_transport {S T U V : Scheme.{u}}
    (f : T ⟶ S) (g : U ⟶ T) (h : V ⟶ U) (M : S.Modules) :
    (Scheme.Modules.pullbackComp h g).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.pullbackComp (h ≫ g) f).hom.app M ≫
      (Scheme.Modules.pullbackCongr (Category.assoc h g f)).hom.app M =
    (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app M) ≫
      (Scheme.Modules.pullbackComp h (g ≫ f)).hom.app M := by
  have hc := congrArg (fun a => a.app M) (Scheme.Modules.pseudofunctor_associativity h g f)
  change (Scheme.Modules.pullbackComp h (g ≫ f)).inv.app M ≫
    (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).inv.app M) ≫
    (Scheme.Modules.pullbackComp h g).hom.app ((Scheme.Modules.pullback f).obj M) ≫
    (Scheme.Modules.pullbackComp (h ≫ g) f).hom.app M =
    (Scheme.Modules.pullbackCongr (Category.assoc h g f)).inv.app M at hc
  have ha := cancel_iso_inv
    ((Scheme.Modules.pullback h).mapIso ((Scheme.Modules.pullbackComp g f).app M)).symm _ _
    (cancel_iso_inv ((Scheme.Modules.pullbackComp h (g ≫ f)).app M).symm _ _ hc)
  have ht := congrArg (· ≫ (Scheme.Modules.pullbackCongr (Category.assoc h g f)).hom.app M) ha
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using ht

/-- Composition coherence of the actual frame-torsor projections, with
base-map equality transport explicit and every carrier comparison canonical. -/
theorem frameProjection_comp [Finite sig.SortType]
    {T U W : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) (E : SchemeRealization P rank b)
    (f : U ⟶ T) (g : W ⟶ U) :
    (frameProjection P rank ((schemeRealizationPullback P rank b f).obj E) g).left ≫
      (frameProjection P rank E f).left =
    (frameSchemeBaseMapCongrIso P rank (Category.assoc g f b).symm
      ((schemeRealizationPullback P rank (f ≫ b) g).obj
        ((schemeRealizationPullback P rank b f).obj E))).hom.left ≫
      (frameSchemeIsoOfRealizationIso P rank ((schemeRealizationPullbackComp P rank b f g).app E)).hom.left ≫
      (frameProjection P rank E (g ≫ f)).left := by
  let B := (schemeRealizationPullback P rank b f).obj E
  let D := (schemeRealizationPullback P rank (f ≫ b) g).obj B
  let X := frameScheme P rank D
  let V : Over W := Over.mk X.hom
  let x : V ⟶ X := Over.homMk (𝟙 X.left) (Category.id_comp X.hom)
  let e := (schemeRealizationPullbackComp P rank b f g).app E
  let c := frameSchemeBaseMapCongrIso P rank (Category.assoc g f b).symm D
  let i := frameSchemeIsoOfRealizationIso P rank e
  let q₁ := (Over.map g).map x ≫ frameProjection P rank B g
  let q := (Over.map f).map q₁ ≫ frameProjection P rank E f
  let q' : (Over.map (g ≫ f)).obj V ⟶ frameScheme P rank E :=
    Over.homMk q.left ((Over.w q).trans (Category.assoc V.hom g f))
  let r₀ : V ⟶ frameScheme P rank ((schemeRealizationPullback P rank b (g ≫ f)).obj E) :=
    (x ≫ c.hom) ≫ i.hom
  let r := (Over.map (g ≫ f)).map r₀ ≫ frameProjection P rank E (g ≫ f)
  have hp₁ := frameProjection_points P rank B g V x
  change framePointOverEquiv P rank B ((Over.map g).obj V) q₁ = _ at hp₁
  have hp := frameProjection_points P rank E f ((Over.map g).obj V) q₁
  dsimp only [B] at hp₁
  rw [hp₁] at hp
  change framePointOverEquiv P rank E (Over.mk ((V.hom ≫ g) ≫ f)) q = _ at hp
  have hq := framePointOverEquiv_cast P rank E (Category.assoc V.hom g f) q
  change framePointOverEquiv P rank E ((Over.map (g ≫ f)).obj V) q' =
    (fun s => framePointOverEquiv P rank E (Over.mk ((V.hom ≫ g) ≫ f)) q s ≪≫
      (Scheme.Modules.pullbackCongr (Category.assoc V.hom g f)).app (E.obj.carrier s)) at hq
  rw [hp] at hq
  have hr := frameProjection_points P rank E (g ≫ f) V r₀
  have hi := frameSchemeIsoOfRealizationIso_points P rank e V (x ≫ c.hom)
  have hc := frameSchemeBaseMapCongrIso_points P rank (Category.assoc g f b).symm D V x
  dsimp only [Functor.comp_obj, Functor.id_obj, c, D, B] at hi
  dsimp only [D, B] at hc
  have hi := hi.trans (congrArg (mapFrames P rank e V.hom) hc)
  dsimp only [r₀, i, c, D, B, Functor.comp_obj, Functor.id_obj] at hr
  have hr := hr.trans (congrArg (pullbackFramesEquiv P rank E (g ≫ f) V) hi)
  have hqr : q' = r := by
    apply (framePointOverEquiv P rank E ((Over.map (g ≫ f)).obj V)).injective
    dsimp only [r, r₀, i, c, D, B, Functor.comp_obj, Functor.id_obj]
    refine hq.trans (Eq.trans ?_ hr.symm)
    funext s
    apply Iso.ext
    simp only [pullbackFramesEquiv_apply, mapFrames_hom, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc]
    change (framePointOverEquiv P rank ((schemeRealizationPullback P rank (f ≫ b) g).obj
        ((schemeRealizationPullback P rank b f).obj E)) V x s).hom ≫
        (Scheme.Modules.pullbackComp V.hom g).hom.app ((Scheme.Modules.pullback f).obj (E.obj.carrier s)) ≫
        (Scheme.Modules.pullbackComp (V.hom ≫ g) f).hom.app (E.obj.carrier s) ≫
        (Scheme.Modules.pullbackCongr (Category.assoc V.hom g f)).hom.app (E.obj.carrier s) =
      (framePointOverEquiv P rank ((schemeRealizationPullback P rank (f ≫ b) g).obj
        ((schemeRealizationPullback P rank b f).obj E)) V x s).hom ≫
        (Scheme.Modules.pullback V.hom).map
          (((schemeRealizationBaseMapCongrForgetIso P rank (Category.assoc g f b).symm).app D).inv.onSort s) ≫
        (Scheme.Modules.pullback V.hom).map (e.hom.hom.onSort s) ≫
        (Scheme.Modules.pullbackComp V.hom (g ≫ f)).hom.app (E.obj.carrier s)
    rw [← Functor.map_comp_assoc, realizationPullbackComp_onSort]
    exact congrArg ((framePointOverEquiv P rank ((schemeRealizationPullback P rank (f ≫ b) g).obj
        ((schemeRealizationPullback P rank b f).obj E)) V x s).hom ≫ ·)
      (module_pullbackComp_assoc_transport f g V.hom (E.obj.carrier s))
  have hleft := congrArg (fun t : (Over.map (g ≫ f)).obj V ⟶ frameScheme P rank E => t.left) hqr
  change ((𝟙 X.left ≫ (frameProjection P rank B g).left) ≫ (frameProjection P rank E f).left) =
    ((𝟙 X.left ≫ c.hom.left) ≫ i.hom.left) ≫ (frameProjection P rank E (g ≫ f)).left at hleft
  simpa only [Category.id_comp, Category.assoc] using hleft

end
end SHIGURE.RealizationFamilies.Quotient
