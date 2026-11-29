import Formal.SHIGURE.Part2.Quotient.BasedRealizationGeometry
import Formal.SHIGURE.Part2.Quotient.QuotientPullback

/-! # Functoriality of the actual carrier-frame torsor

The forward construction of Theorem 6.7 sends an actual realization
isomorphism to postcomposition of every actual frame. Relative Yoneda
constructs the scheme map; native equivariance and coefficient preservation
are consequences of its evaluation on arbitrary test schemes.

## Implementation notes
The frame sheaf representation is reused rather than choosing new local
trivializations. All module comparisons are the canonical pullback comparisons.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory

noncomputable section
universe u
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- API for the actual carrier isomorphism of a realization isomorphism. -/
def realizationCarrierIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) (s : sig.SortType) :
    E.obj.carrier s ≅ F.obj.carrier s :=
  schemeTensorCarrierIso ((ObjectProperty.ι _).mapIso e) s

/-- Theorem 6.7 on frames: postcompose with the pulled-back actual realization isomorphism. -/
def mapFrames {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) (f : U ⟶ T) :
    Frames P rank E f ≃ Frames P rank F f :=
  Equiv.piCongrRight fun s =>
    { toFun := fun a => a ≪≫ (Scheme.Modules.pullback f).mapIso (realizationCarrierIso P rank e s)
      invFun := fun a => a ≪≫ (Scheme.Modules.pullback f).mapIso (realizationCarrierIso P rank e s).symm
      left_inv := fun a => Iso.ext (by simp)
      right_inv := fun a => Iso.ext (by simp) }

/-- Frame transport commutes with every test morphism and its canonical module comparisons. -/
theorem mapFrames_natural_over {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) {U V : Over T} (f : V ⟶ U)
    (a : Frames P rank E U.hom) :
    mapFrames P rank e V.hom
      (fun s => pullFrames P rank E U.hom f.left a s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s)) =
    (fun s => pullFrames P rank F U.hom f.left (mapFrames P rank e U.hom a) s ≪≫
      (Scheme.Modules.pullbackCongr (Over.w f)).app (F.obj.carrier s)) := by
  funext s
  apply Iso.ext
  change (((freeModuleSheafPullbackIso f.left (rank s)).symm ≪≫
    (Scheme.Modules.pullback f.left).mapIso (a s) ≪≫
    (Scheme.Modules.pullbackComp f.left U.hom).app (E.obj.carrier s) ≪≫
    (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s)) ≪≫
    (Scheme.Modules.pullback V.hom).mapIso (realizationCarrierIso P rank e s)).hom =
    ((freeModuleSheafPullbackIso f.left (rank s)).symm ≪≫
    (Scheme.Modules.pullback f.left).mapIso (a s ≪≫
      (Scheme.Modules.pullback U.hom).mapIso (realizationCarrierIso P rank e s)) ≪≫
    (Scheme.Modules.pullbackComp f.left U.hom).app (F.obj.carrier s) ≪≫
    (Scheme.Modules.pullbackCongr (Over.w f)).app (F.obj.carrier s)).hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  have h₁ := (Scheme.Modules.pullbackCongr (Over.w f)).hom.naturality
    (realizationCarrierIso P rank e s).hom
  have h₂ := (Scheme.Modules.pullbackComp f.left U.hom).hom.naturality
    (realizationCarrierIso P rank e s).hom
  dsimp only [Functor.comp_map] at h₁ h₂
  exact congrArg ((freeModuleSheafPullbackIso f.left (rank s)).symm.hom ≫ ·)
    (congrArg ((Scheme.Modules.pullback f.left).map (a s).hom ≫ ·)
      ((congrArg (((Scheme.Modules.pullbackComp f.left U.hom).app (E.obj.carrier s)).hom ≫ ·) h₁.symm).trans
        (Category.assoc _ _ _).symm |>.trans
          (congrArg (· ≫ ((Scheme.Modules.pullbackCongr (Over.w f)).app (F.obj.carrier s)).hom) h₂.symm) |>.trans
          (Category.assoc _ _ _)))

/-- The natural actual frame bijection gives the frame-sheaf isomorphism. -/
def frameSheafIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) :
    frameSheaf P rank E ≅ frameSheaf P rank F := by
  apply (fullyFaithfulSheafToPresheaf _ _).preimageIso
  refine NatIso.ofComponents (fun U =>
    ((frameSheafPointsEquiv P rank E U.unop).trans
      ((mapFrames P rank e U.unop.hom).trans
        (frameSheafPointsEquiv P rank F U.unop).symm)).toIso) ?_
  intro U V f
  ext a
  apply (frameSheafPointsEquiv P rank F V.unop).injective
  change frameSheafPointsEquiv P rank F V.unop
    ((frameSheafPointsEquiv P rank F V.unop).symm
      (mapFrames P rank e V.unop.hom (frameSheafPointsEquiv P rank E V.unop
        ((frameSheaf P rank E).val.map f a)))) = _
  rw [Equiv.apply_symm_apply]
  change _ = frameSheafPointsEquiv P rank F V.unop
    ((frameSheaf P rank F).val.map f
      ((frameSheafPointsEquiv P rank F U.unop).symm
        (mapFrames P rank e U.unop.hom (frameSheafPointsEquiv P rank E U.unop a))))
  have hE := frameSheafPointsEquiv_natural_over P rank E f.unop a
  have hF := frameSheafPointsEquiv_natural_over P rank F f.unop
    ((frameSheafPointsEquiv P rank F U.unop).symm
      (mapFrames P rank e U.unop.hom (frameSheafPointsEquiv P rank E U.unop a)))
  change frameSheafPointsEquiv P rank E V.unop ((frameSheaf P rank E).val.map f a) = _ at hE
  change frameSheafPointsEquiv P rank F V.unop ((frameSheaf P rank F).val.map f _) = _ at hF
  rw [hE, hF, Equiv.apply_symm_apply]
  exact mapFrames_natural_over P rank e f.unop _


/-- A represented sheaf map evaluates on the original relative sections. -/
private theorem readMap_pointEquiv {S : Scheme.{u}} {F G : Copying.ZariskiSheaf S}
    (R : Copying.RelativeRepresentation F) (Q : Copying.RelativeRepresentation G)
    (m : F ⟶ G) (U : Over S) (x : U ⟶ R.space) :
    Q.pointEquiv U (x ≫ R.readMap Q m) = m.val.app (op U) (R.pointEquiv U x) := by
  let p := (Copying.relativePointsEquiv S U R.space).symm x
  have hp := Copying.relativePointsMap_app (R.readMap Q m) p
  rw [Equiv.apply_symm_apply] at hp
  rw [Copying.RelativeRepresentation.pointEquiv_apply,
    ← hp, Equiv.symm_apply_apply]
  have h := congrArg (fun t => Q.points.hom.val.app (op U) (t.val.app (op U) p))
    (R.readMap_points Q m)
  change Q.points.hom.val.app (op U)
    ((Copying.relativePointsMap (R.readMap Q m)).val.app (op U) p) = _ at h
  refine h.trans ?_
  have hi := congrArg (fun t : G ⟶ G => t.val.app (op U) (m.val.app (op U)
    (R.points.hom.val.app (op U) p))) Q.points.inv_hom_id
  exact hi

/-- The native scheme isomorphism representing actual frame postcomposition. -/
def frameSchemeIsoOfRealizationIso [Finite sig.SortType]
    {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) :
    frameScheme P rank E ≅ frameScheme P rank F :=
  (frameSheafRepresentation P rank E).readIso (frameSheafRepresentation P rank F)
    (frameSheafIso P rank e)

/-- Every test morphism of the native frame scheme is sent to actual postcomposition. -/
theorem frameSchemeIsoOfRealizationIso_points [Finite sig.SortType]
    {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) (U : Over T)
    (x : U ⟶ frameScheme P rank E) :
    framePointOverEquiv P rank F U (x ≫ (frameSchemeIsoOfRealizationIso P rank e).hom) =
      mapFrames P rank e U.hom (framePointOverEquiv P rank E U x) := by
  change frameSheafPointsEquiv P rank F U
    ((frameSheafRepresentation P rank F).pointEquiv U
      (x ≫ (frameSheafRepresentation P rank E).readMap
        (frameSheafRepresentation P rank F) (frameSheafIso P rank e).hom)) = _
  rw [readMap_pointEquiv]
  change frameSheafPointsEquiv P rank F U
    ((frameSheafPointsEquiv P rank F U).symm
      (mapFrames P rank e U.hom (frameSheafPointsEquiv P rank E U
        ((frameSheafRepresentation P rank E).pointEquiv U x)))) = _
  exact Equiv.apply_symm_apply _ _


/-- Frame postcomposition respects the original right precomposition action. -/
theorem mapFrames_actFrames {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) (f : U ⟶ T)
    (a : Frames P rank E f)
    (g : ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U, ⊤)) :
    mapFrames P rank e f (actFrames P rank E f a g) =
      actFrames P rank F f (mapFrames P rank e f a) g := by
  funext s
  exact Iso.trans_assoc _ _ _

/-- Pointwise equivariance constructs the native action diagram on its universal pair. -/
private theorem frame_equivariant_of_points {S : Scheme.{u}} {G : Grp (Over S)}
    {X Y : Over S} (a : RightSchemeAction G X) (c : RightSchemeAction G Y) (i : X ≅ Y)
    (h : ∀ (U : Over S) (x : U ⟶ X) (g : U ⟶ G.X),
      CartesianMonoidalCategory.lift (x ≫ i.hom) g ≫ c.action =
        (CartesianMonoidalCategory.lift x g ≫ a.action) ≫ i.hom) :
    (i.hom ⊗ₘ 𝟙 G.X) ≫ c.action = a.action ≫ i.hom := by
  have hp : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst X G.X ≫ i.hom)
      (CartesianMonoidalCategory.snd X G.X) = i.hom ⊗ₘ 𝟙 G.X := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.tensorHom_fst]
    · simp only [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
  have ht := h (X ⊗ G.X) (CartesianMonoidalCategory.fst X G.X) (CartesianMonoidalCategory.snd X G.X)
  rw [CartesianMonoidalCategory.lift_fst_snd, Category.id_comp, hp] at ht
  exact ht

/-- The actual realization isomorphism induces an isomorphism of native frame torsors. -/
def frameTorsorIsoOfRealizationIso [Finite sig.SortType]
    {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) :
    RightTorsor.Iso (frameTorsor P rank E) (frameTorsor P rank F) where
  iso := frameSchemeIsoOfRealizationIso P rank e
  equivariant := by
    apply frame_equivariant_of_points (frameAction P rank E) (frameAction P rank F)
      (frameSchemeIsoOfRealizationIso P rank e)
    intro U x g
    apply (framePointOverEquiv P rank F U).injective
    rw [frameAction_points, framePointAction_frames,
      frameSchemeIsoOfRealizationIso_points,
      frameSchemeIsoOfRealizationIso_points,
      frameAction_points, framePointAction_frames]
    exact (mapFrames_actFrames P rank e U.hom _ _).symm

/-- Isomorphic actual realizations give the same coefficient point in the corresponding frames. -/
theorem basedFrameRealization_mapFrames_point [Finite sig.SortType]
    {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) (f : U ⟶ T) (a : Frames P rank E f) :
    basedPoint P rank (basedFrameRealization P rank E f a) =
      basedPoint P rank (basedFrameRealization P rank F f (mapFrames P rank e f a)) := by
  apply basedPoint_eq_of_markedIso
  exact Marked.schemeMarkedIsoMk P rank rank _ _
    ((ObjectProperty.ι _).mapIso ((schemeStructurePullbackFunctor f).mapIso
      ((schemeRealizationToQuasiCoherent P rank b).mapIso e)))
    (fun s => rfl)

/-- The native frame-torsor isomorphism preserves the actual coefficient morphism. -/
theorem frameTorsorIsoOfRealizationIso_coefficient [Finite sig.SortType]
    {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b} (e : E ≅ F) :
    (Over.map b).map (frameTorsorIsoOfRealizationIso P rank e).iso.hom ≫
      frameCoefficientMap P rank F = frameCoefficientMap P rank E := by
  apply Over.OverMorphism.ext
  change (frameSchemeIsoOfRealizationIso P rank e).hom.left ≫
    (frameCoefficientMap P rank F).left = (frameCoefficientMap P rank E).left
  have h := frameCoefficientMap_points P rank F (frameScheme P rank E)
    (frameSchemeIsoOfRealizationIso P rank e).hom
  have hp := frameSchemeIsoOfRealizationIso_points P rank e (frameScheme P rank E)
    (𝟙 (frameScheme P rank E))
  rw [Category.id_comp] at hp
  rw [h, hp]
  have hE := frameCoefficientMap_points P rank E (frameScheme P rank E) (𝟙 _)
  change 𝟙 _ ≫ (frameCoefficientMap P rank E).left = _ at hE
  rw [Category.id_comp] at hE
  exact (congrArg (fun z => z.left) (basedFrameRealization_mapFrames_point P rank e
    (frameScheme P rank E).hom (framePointOverEquiv P rank E (frameScheme P rank E) (𝟙 _)))).symm.trans hE.symm


/-- Identity realization transport fixes every actual frame. -/
theorem mapFrames_refl {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (a : Frames P rank E f) :
    mapFrames P rank (Iso.refl E) f a = a := by
  funext s
  apply Iso.ext
  change (a s).hom ≫ (Scheme.Modules.pullback f).map (𝟙 (E.obj.carrier s)) = (a s).hom
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Actual frame transport preserves composition of realization isomorphisms. -/
theorem mapFrames_trans {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F H : SchemeRealization P rank b} (e : E ≅ F) (d : F ≅ H)
    (f : U ⟶ T) (a : Frames P rank E f) :
    mapFrames P rank (e ≪≫ d) f a = mapFrames P rank d f (mapFrames P rank e f a) := by
  funext s
  apply Iso.ext
  change (a s).hom ≫ (Scheme.Modules.pullback f).map (e.hom.hom.onSort s ≫ d.hom.hom.onSort s) =
    ((a s).hom ≫ (Scheme.Modules.pullback f).map (e.hom.hom.onSort s)) ≫
      (Scheme.Modules.pullback f).map (d.hom.hom.onSort s)
  rw [Functor.map_comp, Category.assoc]

/-- Relative Yoneda preserves the identity in the forward frame construction. -/
theorem frameSchemeIsoOfRealizationIso_id [Finite sig.SortType]
    {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (frameSchemeIsoOfRealizationIso P rank (Iso.refl E)).hom = 𝟙 (frameScheme P rank E) := by
  apply (framePointOverEquiv P rank E (frameScheme P rank E)).injective
  have h := frameSchemeIsoOfRealizationIso_points P rank (Iso.refl E) (frameScheme P rank E) (𝟙 _)
  rw [Category.id_comp, mapFrames_refl] at h
  exact h

/-- Relative Yoneda preserves composition in the forward frame construction. -/
theorem frameSchemeIsoOfRealizationIso_comp [Finite sig.SortType]
    {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F H : SchemeRealization P rank b} (e : E ≅ F) (d : F ≅ H) :
    (frameSchemeIsoOfRealizationIso P rank (e ≪≫ d)).hom =
      (frameSchemeIsoOfRealizationIso P rank e).hom ≫ (frameSchemeIsoOfRealizationIso P rank d).hom := by
  apply (framePointOverEquiv P rank H (frameScheme P rank E)).injective
  have h := frameSchemeIsoOfRealizationIso_points P rank (e ≪≫ d) (frameScheme P rank E) (𝟙 _)
  rw [Category.id_comp, mapFrames_trans] at h
  rw [h, frameSchemeIsoOfRealizationIso_points]
  have he := frameSchemeIsoOfRealizationIso_points P rank e (frameScheme P rank E) (𝟙 _)
  rw [Category.id_comp] at he
  rw [he]

end
end SHIGURE.RealizationFamilies.Quotient
