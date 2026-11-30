import Formal.SHIGURE.Part2.Quotient.FrameTorsorMorphisms

/-! # Arbitrary base change of the actual frame torsor

The frame scheme of a pulled-back realization is compared with the actual
fiber product of its frame scheme. Canonical module pullback comparisons
construct the comparison on every test scheme, rather than supplying it
as an assumption.

## Implementation notes
The construction uses the existing frame sheaf representation and its
relative Yoneda API. Module coherence is proved before instantiating the
actual carrier sheaves, keeping the categorical diagrams small.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory

noncomputable section
universe u

/-- Abstract cancellation of the two inverse comparison isomorphisms. -/
private theorem cancel_iso_chain {C : Type*} [Category C] {A B D Z : C}
    (i : A ≅ B) (j : B ≅ D) (x : D ⟶ Z) (y : A ⟶ Z)
    (h : i.hom ≫ j.hom ≫ x = y) : x = j.inv ≫ i.inv ≫ y := by
  rw [← h]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Canonical module pullback comparisons associate on each actual module sheaf. -/
private theorem module_pullbackComp_assoc {S T U V : Scheme.{u}}
    (f : T ⟶ S) (g : U ⟶ T) (h : V ⟶ U) (M : S.Modules) :
    (Scheme.Modules.pullbackComp h g).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.pullbackComp (h ≫ g) f).hom.app M =
    (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app M) ≫
      (Scheme.Modules.pullbackComp h (g ≫ f)).hom.app M ≫
      (Scheme.Modules.pullbackCongr (Category.assoc h g f).symm).hom.app M := by
  have hc := congrArg (fun a => a.app M) (Scheme.Modules.pseudofunctor_associativity h g f)
  change (Scheme.Modules.pullbackComp h (g ≫ f)).inv.app M ≫
    (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).inv.app M) ≫
    (Scheme.Modules.pullbackComp h g).hom.app ((Scheme.Modules.pullback f).obj M) ≫
    (Scheme.Modules.pullbackComp (h ≫ g) f).hom.app M =
    (Scheme.Modules.pullbackCongr (Category.assoc h g f).symm).hom.app M at hc
  exact cancel_iso_chain ((Scheme.Modules.pullbackComp h (g ≫ f)).app M).symm
    ((Scheme.Modules.pullback h).mapIso ((Scheme.Modules.pullbackComp g f).app M)).symm
    _ _ hc


/-- Module composition comparisons respect a commuting triangle of test schemes. -/
private theorem module_pullbackComp_triangle {S T U V : Scheme.{u}}
    (f : T ⟶ S) (g : U ⟶ T) (h : V ⟶ U) (j : V ⟶ T) (w : h ≫ g = j) (w' : h ≫ (g ≫ f) = j ≫ f) (M : S.Modules) :
    (Scheme.Modules.pullbackComp h g).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.pullbackCongr w).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.pullbackComp j f).hom.app M =
    (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app M) ≫
      (Scheme.Modules.pullbackComp h (g ≫ f)).hom.app M ≫
      (Scheme.Modules.pullbackCongr w').hom.app M := by
  subst j
  simpa only [Scheme.Modules.pullbackCongr, eqToIso_refl, NatTrans.id_app,
    Category.id_comp] using module_pullbackComp_assoc f g h M


/-- Lift a commuting triangle of module maps to the isomorphisms of frames. -/
private theorem map_frame_iso_triangle {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B B' : C} {Z Y Y' Z' X : D}
    (c : Z ≅ F.obj A) (a : A ≅ B) (b : B ≅ B')
    (i : F.obj B ≅ Y) (j : Y ≅ Y') (k : Y' ≅ Z')
    (l : F.obj B' ≅ X) (m : X ≅ Z')
    (h : i.hom ≫ j.hom ≫ k.hom = F.map b.hom ≫ l.hom ≫ m.hom) :
    ((c ≪≫ F.mapIso a ≪≫ i) ≪≫ j) ≪≫ k = (c ≪≫ F.mapIso (a ≪≫ b) ≪≫ l) ≪≫ m := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Functor.mapIso_hom, F.map_comp, Category.assoc] using
    congrArg (fun t => c.hom ≫ F.map a.hom ≫ t) h

/-- Postcomposition of one module frame respects an arbitrary test triangle. -/
private theorem module_framePullback_natural {S T U V : Scheme.{u}}
    (f : T ⟶ S) (g : U ⟶ T) (h : V ⟶ U) (j : V ⟶ T) (w : h ≫ g = j) (w' : h ≫ (g ≫ f) = j ≫ f)
    (M : S.Modules) {L : U.Modules} {N : V.Modules}
    (c : N ≅ (Scheme.Modules.pullback h).obj L)
    (a : L ≅ (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M)) :
    ((c ≪≫ (Scheme.Modules.pullback h).mapIso a ≪≫
      (Scheme.Modules.pullbackComp h g).app ((Scheme.Modules.pullback f).obj M)) ≪≫
      (Scheme.Modules.pullbackCongr w).app ((Scheme.Modules.pullback f).obj M)) ≪≫
      (Scheme.Modules.pullbackComp j f).app M =
    (c ≪≫ (Scheme.Modules.pullback h).mapIso (a ≪≫ (Scheme.Modules.pullbackComp g f).app M) ≪≫
      (Scheme.Modules.pullbackComp h (g ≫ f)).app M) ≪≫
      (Scheme.Modules.pullbackCongr w').app M := by
  subst j
  exact map_frame_iso_triangle (Scheme.Modules.pullback h) c a
    ((Scheme.Modules.pullbackComp g f).app M)
    ((Scheme.Modules.pullbackComp h g).app ((Scheme.Modules.pullback f).obj M))
    ((Scheme.Modules.pullbackCongr (rfl : h ≫ g = h ≫ g)).app ((Scheme.Modules.pullback f).obj M))
    ((Scheme.Modules.pullbackComp (h ≫ g) f).app M)
    ((Scheme.Modules.pullbackComp h (g ≫ f)).app M)
    ((Scheme.Modules.pullbackCongr w').app M) (module_pullbackComp_triangle f g h (h ≫ g) rfl w' M)


variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- A frame of the actual pulled-back carrier gives a frame of the original
carrier on the same test scheme by the canonical module composition comparison. -/
def pullbackFramesEquiv {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (V : Over U) :
    Frames P rank ((schemeRealizationPullback P rank b f).obj E) V.hom ≃
      Frames P rank E (V.hom ≫ f) :=
  Equiv.piCongrRight fun s =>
    { toFun := fun a => a ≪≫ (Scheme.Modules.pullbackComp V.hom f).app (E.obj.carrier s)
      invFun := fun a => a ≪≫ ((Scheme.Modules.pullbackComp V.hom f).app (E.obj.carrier s)).symm
      left_inv := fun a => Iso.ext (by simp)
      right_inv := fun a => Iso.ext (by simp) }


/-- Evaluation of the canonical frame pullback comparison on each named sort. -/
theorem pullbackFramesEquiv_apply {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (V : Over U)
    (a : Frames P rank ((schemeRealizationPullback P rank b f).obj E) V.hom) (s : sig.SortType) :
    pullbackFramesEquiv P rank E f V a s =
      a s ≪≫ (Scheme.Modules.pullbackComp V.hom f).app (E.obj.carrier s) := rfl

/-- The frame comparison commutes with every morphism of arbitrary test schemes. -/
theorem pullbackFramesEquiv_natural {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) {V W : Over U} (g : W ⟶ V)
    (a : Frames P rank ((schemeRealizationPullback P rank b f).obj E) V.hom) :
    pullbackFramesEquiv P rank E f W
      (fun s => pullFrames P rank ((schemeRealizationPullback P rank b f).obj E) V.hom g.left a s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w g)).app
          (((schemeRealizationPullback P rank b f).obj E).obj.carrier s)) =
    (fun s => pullFrames P rank E ((Over.map f).obj V).hom g.left
        (pullbackFramesEquiv P rank E f V a) s ≪≫
      (Scheme.Modules.pullbackCongr (Over.w ((Over.map f).map g))).app (E.obj.carrier s)) := by
  funext s
  simp only [pullbackFramesEquiv_apply, pullFrames]
  exact module_framePullback_natural f V.hom g.left W.hom (Over.w g) (Over.w ((Over.map f).map g)) (E.obj.carrier s)
    (freeModuleSheafPullbackIso g.left (rank s)).symm (a s)

/-- The actual frame sheaf commutes with arbitrary scheme base change. -/
def frameSheafPullbackIso {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) :
    frameSheaf P rank ((schemeRealizationPullback P rank b f).obj E) ≅
      (Scheme.zariskiTopology.overMapPullback (Type u) f).obj (frameSheaf P rank E) := by
  apply (fullyFaithfulSheafToPresheaf _ _).preimageIso
  refine NatIso.ofComponents (fun V =>
    ((frameSheafPointsEquiv P rank ((schemeRealizationPullback P rank b f).obj E) V.unop).trans
      ((pullbackFramesEquiv P rank E f V.unop).trans
        (frameSheafPointsEquiv P rank E ((Over.map f).obj V.unop)).symm)).toIso) ?_
  intro V W g
  ext a
  apply (frameSheafPointsEquiv P rank E ((Over.map f).obj W.unop)).injective
  change frameSheafPointsEquiv P rank E ((Over.map f).obj W.unop)
    ((frameSheafPointsEquiv P rank E ((Over.map f).obj W.unop)).symm
      (pullbackFramesEquiv P rank E f W.unop
        (frameSheafPointsEquiv P rank ((schemeRealizationPullback P rank b f).obj E) W.unop
          ((frameSheaf P rank ((schemeRealizationPullback P rank b f).obj E)).val.map g a)))) =
    frameSheafPointsEquiv P rank E ((Over.map f).obj W.unop)
      ((frameSheaf P rank E).val.map ((Over.map f).map g.unop).op
        ((frameSheafPointsEquiv P rank E ((Over.map f).obj V.unop)).symm
          (pullbackFramesEquiv P rank E f V.unop
            (frameSheafPointsEquiv P rank ((schemeRealizationPullback P rank b f).obj E) V.unop a))))
  rw [Equiv.apply_symm_apply, frameSheafPointsEquiv_natural_over, Equiv.apply_symm_apply]
  have h := frameSheafPointsEquiv_natural_over P rank
    ((schemeRealizationPullback P rank b f).obj E) g.unop a
  change frameSheafPointsEquiv P rank ((schemeRealizationPullback P rank b f).obj E) W.unop
    ((frameSheaf P rank ((schemeRealizationPullback P rank b f).obj E)).val.map g a) = _ at h
  rw [h]
  exact pullbackFramesEquiv_natural P rank E f g.unop _

/-- A represented sheaf map reads the original relative sections. -/
private theorem pullback_readMap_pointEquiv {S : Scheme.{u}} {F G : Copying.ZariskiSheaf S}
    (R : Copying.RelativeRepresentation F) (Q : Copying.RelativeRepresentation G)
    (m : F ⟶ G) (V : Over S) (x : V ⟶ R.space) :
    Q.pointEquiv V (x ≫ R.readMap Q m) = m.val.app (op V) (R.pointEquiv V x) := by
  let p := (Copying.relativePointsEquiv S V R.space).symm x
  have hp := Copying.relativePointsMap_app (R.readMap Q m) p
  rw [Equiv.apply_symm_apply] at hp
  rw [Copying.RelativeRepresentation.pointEquiv_apply, ← hp, Equiv.symm_apply_apply]
  have h := congrArg (fun t => Q.points.hom.val.app (op V) (t.val.app (op V) p))
    (R.readMap_points Q m)
  change Q.points.hom.val.app (op V)
    ((Copying.relativePointsMap (R.readMap Q m)).val.app (op V) p) = _ at h
  refine h.trans ?_
  exact congrArg (fun t : G ⟶ G => t.val.app (op V) (m.val.app (op V)
    (R.points.hom.val.app (op V) p))) Q.points.inv_hom_id

/-- The actual frame scheme of a pulled-back realization is the actual
fiber product of its original frame scheme. -/
def frameSchemePullbackIso [Finite sig.SortType]
    {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) :
    frameScheme P rank ((schemeRealizationPullback P rank b f).obj E) ≅
      schemeOverBaseChange (frameScheme P rank E) f :=
  (frameSheafRepresentation P rank ((schemeRealizationPullback P rank b f).obj E)).readIso
    ((frameSheafRepresentation P rank E).baseChange f) (frameSheafPullbackIso P rank E f)

/-- Every test scheme sees the canonical comparison of actual pulled-back frames. -/
theorem frameSchemePullbackIso_points [Finite sig.SortType]
    {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (V : Over U)
    (x : V ⟶ frameScheme P rank ((schemeRealizationPullback P rank b f).obj E)) :
    framePointOverEquiv P rank E ((Over.map f).obj V)
      (schemeOverBaseChangePoints (frameScheme P rank E) f V
        (x ≫ (frameSchemePullbackIso P rank E f).hom)) =
    pullbackFramesEquiv P rank E f V
      (framePointOverEquiv P rank ((schemeRealizationPullback P rank b f).obj E) V x) := by
  change frameSheafPointsEquiv P rank E ((Over.map f).obj V)
    (((frameSheafRepresentation P rank E).baseChange f).pointEquiv V
      (x ≫ (frameSheafRepresentation P rank ((schemeRealizationPullback P rank b f).obj E)).readMap
        ((frameSheafRepresentation P rank E).baseChange f) (frameSheafPullbackIso P rank E f).hom)) = _
  rw [pullback_readMap_pointEquiv]
  change frameSheafPointsEquiv P rank E ((Over.map f).obj V)
    ((frameSheafPointsEquiv P rank E ((Over.map f).obj V)).symm
      (pullbackFramesEquiv P rank E f V
        (frameSheafPointsEquiv P rank ((schemeRealizationPullback P rank b f).obj E) V
          ((frameSheafRepresentation P rank ((schemeRealizationPullback P rank b f).obj E)).pointEquiv V x)))) = _
  exact Equiv.apply_symm_apply _ _

/-- Coefficients of the iterated actual pullback are the coefficients
in the canonically compared frame on the original realization. -/
theorem basedFrameRealization_pullbackFrames_point [Finite sig.SortType]
    {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (V : Over U)
    (a : Frames P rank ((schemeRealizationPullback P rank b f).obj E) V.hom) :
    (basedPoint P rank (basedFrameRealization P rank
      ((schemeRealizationPullback P rank b f).obj E) V.hom a)).left =
    (basedPoint P rank (basedFrameRealization P rank E (V.hom ≫ f)
      (pullbackFramesEquiv P rank E f V a))).left := by
  let B := basedFrameRealization P rank ((schemeRealizationPullback P rank b f).obj E) V.hom a
  let B' := basedRealizationBaseCongr P rank (Category.assoc V.hom f b).symm B
  let D := basedFrameRealization P rank E (V.hom ≫ f) (pullbackFramesEquiv P rank E f V a)
  let A := (schemeRealizationToQuasiCoherent P rank b).obj E
  let i := (ObjectProperty.ι (fun C : SchemeTensorStructure V.left sig =>
    ∀ s, IsQuasiCoherentModule (C.carrier s))).mapIso ((schemeStructurePullbackComp f V.hom).app A)
  have e : basedMarkedRealization P rank B' ≅ basedMarkedRealization P rank D :=
    Marked.schemeMarkedIsoMk P rank rank _ _ i (fun s => rfl)
  exact (basedPoint_baseCongr P rank (Category.assoc V.hom f b).symm B).symm.trans
    (congrArg (fun q => q.left) (basedPoint_eq_of_markedIso P rank B' D e))

/-- The actual frame-scheme pullback comparison preserves its coefficient map. -/
theorem frameSchemePullbackIso_coefficient [Finite sig.SortType]
    {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) :
    (Over.map (f ≫ b)).map (frameSchemePullbackIso P rank E f).hom ≫
      (frameTorsor P rank E).baseChangeProjection f ≫ frameCoefficientMap P rank E =
    frameCoefficientMap P rank ((schemeRealizationPullback P rank b f).obj E) := by
  apply Over.OverMorphism.ext
  let F := frameScheme P rank ((schemeRealizationPullback P rank b f).obj E)
  let x := schemeOverBaseChangePoints (frameScheme P rank E) f F
    (frameSchemePullbackIso P rank E f).hom
  change x.left ≫ (frameCoefficientMap P rank E).left = _
  rw [frameCoefficientMap_points]
  have hp := frameSchemePullbackIso_points P rank E f F (𝟙 _)
  rw [Category.id_comp] at hp
  change framePointOverEquiv P rank E ((Over.map f).obj F) x = _ at hp
  rw [hp]
  have hE := frameCoefficientMap_points P rank
    ((schemeRealizationPullback P rank b f).obj E) F (𝟙 _)
  change 𝟙 _ ≫ (frameCoefficientMap P rank ((schemeRealizationPullback P rank b f).obj E)).left = _ at hE
  rw [Category.id_comp] at hE
  exact (basedFrameRealization_pullbackFrames_point P rank E f F
    (framePointOverEquiv P rank ((schemeRealizationPullback P rank b f).obj E) F (𝟙 _))).symm.trans hE.symm


end
end SHIGURE.RealizationFamilies.Quotient
