import Formal.SHIGURE.Part2.Quotient.FrameGroups
import Formal.SHIGURE.Part2.Quotient.FreeFramePullback
import Formal.SHIGURE.Part2.Quotient.FrameSheaf

/-! # Naturality of actual local carrier-frame charts

Common target comparisons cancel in frame ratios. The resulting GL
coordinates and local frame charts commute with all actual test maps.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open CategoryTheory.MonoidalCategory
open scoped TensorProduct MonoidalCategory

noncomputable section

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- Ratios of two transported isomorphisms cancel their common target
comparison and conjugate their source automorphism. -/
private theorem transportedIso_ratio {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B : C} {A' B' : D}
    (e : A' ≅ F.obj A) (c : F.obj B ≅ B') (a b : A ≅ B) :
    (e ≪≫ F.mapIso a ≪≫ c) ≪≫ (e ≪≫ F.mapIso b ≪≫ c).symm =
      e ≪≫ F.mapIso (a ≪≫ b.symm) ≪≫ e.symm := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- Carrier-frame coordinates are the automorphism ratio of the two
actual carrier isomorphisms, read in each named sort. -/
theorem frameCoordinates_apply {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (c a : Frames P rank E f) (s : sig.SortType) :
    frameCoordinates P rank E f c a s =
      freeSheafAutomorphismEquiv U (rank s) (a s ≪≫ (c s).symm) := rfl

/-- Coordinates of two carrier frames commute with arbitrary actual
pullback; the common target comparisons cancel before taking their ratio. -/
theorem frameCoordinates_pullback {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) {U V : Over T} (f : V ⟶ U)
    (a c : Frames P rank E U.hom) (s : sig.SortType) :
    frameCoordinates P rank E V.hom
      (fun s => pullFrames P rank E U.hom f.left c s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s))
      (fun s => pullFrames P rank E U.hom f.left a s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s)) s =
      Matrix.GeneralLinearGroup.map f.left.appTop.hom
        (frameCoordinates P rank E U.hom c a s) := by
  let K := (Scheme.Modules.pullbackComp f.left U.hom).app (E.obj.carrier s) ≪≫
    (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s)
  have hr := transportedIso_ratio (Scheme.Modules.pullback f.left)
    (SchemeDescent.freeModuleSheafPullbackIso f.left (rank s)).symm K (a s) (c s)
  have he :
      (pullFrames P rank E U.hom f.left a s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s)) ≪≫
      (pullFrames P rank E U.hom f.left c s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s)).symm =
        freeSheafAutomorphismPullback f.left (rank s) (a s ≪≫ (c s).symm) := by
    change (((SchemeDescent.freeModuleSheafPullbackIso f.left (rank s)).symm ≪≫
        (Scheme.Modules.pullback f.left).mapIso (a s) ≪≫
        (Scheme.Modules.pullbackComp f.left U.hom).app (E.obj.carrier s)) ≪≫
      (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s)) ≪≫
      (((SchemeDescent.freeModuleSheafPullbackIso f.left (rank s)).symm ≪≫
        (Scheme.Modules.pullback f.left).mapIso (c s) ≪≫
        (Scheme.Modules.pullbackComp f.left U.hom).app (E.obj.carrier s)) ≪≫
      (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s)).symm = _
    simpa only [K, Iso.trans_assoc] using hr
  rw [frameCoordinates_apply, frameCoordinates_apply, he]
  exact freeSheafAutomorphismEquiv_natural f.left (rank s) (a s ≪≫ (c s).symm)

/-- Pulling a fixed chart frame along all further tests is natural; this
uses the frame sheaf's actual restriction, retaining each structural-map equality. -/
private theorem localBaseFrame_natural_over [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f)
    {U W : Over V} (g : W ⟶ U) :
    pullFrames P rank E f W.hom a =
      fun s => pullFrames P rank E (U.hom ≫ f) g.left (pullFrames P rank E f U.hom a) s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w ((Over.map f).map g))).app (E.obj.carrier s) := by
  let F := (frameSheaf P rank E).val
  let a₀ := (frameSheafPointsEquiv P rank E (Over.mk f)).symm a
  let u : (Over.map f).obj U ⟶ Over.mk f := Over.homMk U.hom rfl
  let w : (Over.map f).obj W ⟶ Over.mk f := Over.homMk W.hom rfl
  have fac : (Over.map f).map g ≫ u = w := by
    apply Over.OverMorphism.ext
    exact Over.w g
  have hu : frameSheafPointsEquiv P rank E ((Over.map f).obj U) (F.map u.op a₀) =
      pullFrames P rank E f U.hom a := by
    simpa only [a₀, Equiv.apply_symm_apply] using
      frameSheafPointsEquiv_natural P rank E f U.hom a₀
  have hw : frameSheafPointsEquiv P rank E ((Over.map f).obj W) (F.map w.op a₀) =
      pullFrames P rank E f W.hom a := by
    simpa only [a₀, Equiv.apply_symm_apply] using
      frameSheafPointsEquiv_natural P rank E f W.hom a₀
  have hn := frameSheafPointsEquiv_natural_over P rank E ((Over.map f).map g) (F.map u.op a₀)
  have hs : F.map ((Over.map f).map g).op (F.map u.op a₀) = F.map w.op a₀ := by
    rw [← FunctorToTypes.map_comp_apply, ← op_comp, fac]
  rw [hs, hw, hu] at hn
  exact hn

/-- Two successive base changes of frame-group points retain their original
finite family of GL coordinates on the actual global section ring. -/
private def localFrameGroupCoordinates [Finite sig.SortType]
    {T V : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) (f : V ⟶ T) (U : Over V) :
    (U ⟶ (groupBaseChange (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X) ≃
      ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U.left, ⊤) :=
  (groupBaseChangePoints _ f U).trans
    ((groupBaseChangePoints _ b (Over.mk (U.hom ≫ f))).trans
      (frameGroupPoints rank (Over.mk ((U.hom ≫ f) ≫ b))))

/-- The local frame-group coordinate maps are natural for every map of tests. -/
private theorem localFrameGroupCoordinates_natural [Finite sig.SortType]
    {T V : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) (f : V ⟶ T)
    {U W : Over V} (g : W ⟶ U)
    (x : U ⟶ (groupBaseChange (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X)
    (s : sig.SortType) :
    localFrameGroupCoordinates rank b f W (g ≫ x) s =
      Matrix.GeneralLinearGroup.map g.left.appTop.hom (localFrameGroupCoordinates rank b f U x s) := by
  change frameGroupPoints rank (Over.mk ((W.hom ≫ f) ≫ b))
    (groupBaseChangePoints _ b (Over.mk (W.hom ≫ f))
      (groupBaseChangePoints _ f W (g ≫ x))) s = _
  rw [groupBaseChangePoints_natural, groupBaseChangePoints_natural, frameGroupPoints_natural]
  rfl

/-- The local chart equivalence uses exactly the coordinate matrix
relative to the original chosen chart frame. -/
private theorem localFramePointEquiv_coordinates [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f) (U : Over V)
    (x : U ⟶ (groupBaseChange
      (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X) :
    frameCoordinates P rank E (U.hom ≫ f) (pullFrames P rank E f U.hom a)
      (localFramePointEquiv P rank E f a U x) = localFrameGroupCoordinates rank b f U x :=
  (frameCoordinates P rank E (U.hom ≫ f) (pullFrames P rank E f U.hom a)).apply_symm_apply _

/-- Every local GL chart represents the carrier frames naturally for all
maps of test schemes, with the actual slice structural-map comparison. -/
theorem localFramePointEquiv_natural_over [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f)
    {U W : Over V} (g : W ⟶ U)
    (x : U ⟶ (groupBaseChange
      (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X) :
    localFramePointEquiv P rank E f a W (g ≫ x) =
      fun s => pullFrames P rank E ((Over.map f).obj U).hom g.left
        (localFramePointEquiv P rank E f a U x) s ≪≫
          (Scheme.Modules.pullbackCongr (Over.w ((Over.map f).map g))).app (E.obj.carrier s) := by
  apply (frameCoordinates P rank E (W.hom ≫ f) (pullFrames P rank E f W.hom a)).injective
  funext s
  rw [localFramePointEquiv_coordinates]
  simp only [Over.map_obj_left, Over.map_obj_hom]
  have hc := frameCoordinates_pullback P rank E ((Over.map f).map g)
    (localFramePointEquiv P rank E f a U x) (pullFrames P rank E f U.hom a) s
  simp only [Over.map_obj_left, Over.map_obj_hom, Over.map_map_left] at hc
  rw [← localBaseFrame_natural_over P rank E f a g] at hc
  have hx := congrFun (localFramePointEquiv_coordinates P rank E f a U x) s
  have hright :
      frameCoordinates P rank E (W.hom ≫ f) (pullFrames P rank E f W.hom a)
        (fun s => pullFrames P rank E (U.hom ≫ f) g.left
          (localFramePointEquiv P rank E f a U x) s ≪≫
          (Scheme.Modules.pullbackCongr (Over.w ((Over.map f).map g))).app (E.obj.carrier s)) s =
        Matrix.GeneralLinearGroup.map g.left.appTop.hom (localFrameGroupCoordinates rank b f U x s) := by
    apply hc.trans
    exact congrArg
      (fun z : Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U.left, ⊤) =>
        Matrix.GeneralLinearGroup.map (n := Fin (rank s)) g.left.appTop.hom z) hx
  have hleft : localFrameGroupCoordinates rank b f W (g ≫ x) s =
      Matrix.GeneralLinearGroup.map g.left.appTop.hom (localFrameGroupCoordinates rank b f U x s) :=
    localFrameGroupCoordinates_natural rank b f g x s
  exact hleft.trans hright.symm

end

end SHIGURE.RealizationFamilies.Quotient
