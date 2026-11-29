import Formal.SHIGURE.Part2.Quotient.FrameSchemePullback

/-! # Native base change of the actual frame torsor

Canonical frame-scheme base change is equivariant for the native
frame-group pullback comparison. The original all-test frame formula
proves its compatibility with the actual right action.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory

noncomputable section
universe u
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- The canonical carrier pullback comparison commutes with right frame precomposition. -/
theorem pullbackFramesEquiv_actFrames {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (V : Over U)
    (a : Frames P rank ((schemeRealizationPullback P rank b f).obj E) V.hom)
    (g : ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(V.left, ⊤)) :
    pullbackFramesEquiv P rank E f V
      (actFrames P rank ((schemeRealizationPullback P rank b f).obj E) V.hom a g) =
    actFrames P rank E (V.hom ≫ f) (pullbackFramesEquiv P rank E f V a) g := by
  funext s
  exact Iso.trans_assoc _ _ _

/-- Changing the written coefficient map by equality preserves actual group coordinates. -/
private theorem frameGroupPoints_congr_base [Finite sig.SortType] {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)} (h : b = c)
    (x : Over.mk b ⟶ (frameGroup (k := k) (sig := sig) rank).X)
    (y : Over.mk c ⟶ (frameGroup (k := k) (sig := sig) rank).X) (w : x.left = y.left) :
    frameGroupPoints rank (Over.mk b) x = frameGroupPoints rank (Over.mk c) y := by
  subst c
  exact congrArg (frameGroupPoints rank (Over.mk b)) (Over.OverMorphism.ext w)

/-- The canonical native group pullback comparison retains all original GL coordinates. -/
theorem frameGroupBaseChangePoints_pullbackComp [Finite sig.SortType]
    {T U : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) (f : U ⟶ T) (V : Over U)
    (g : V ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) (f ≫ b)).X) :
    frameGroupBaseChangePointsMulEquiv rank b ((Over.map f).obj V)
      (schemeOverBaseChangePoints
        (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X f V
        (g ≫ (groupBaseChangeComp (frameGroup (k := k) (sig := sig) rank) b f).hom.hom.hom)) =
    frameGroupBaseChangePointsMulEquiv rank (f ≫ b) V g := by
  apply frameGroupPoints_congr_base rank (Category.assoc V.hom f b)
  change ((g.left ≫ (groupBaseChangeComp (frameGroup (k := k) (sig := sig) rank) b f).hom.hom.hom.left) ≫
    pullback.fst (pullback.snd (frameGroup (k := k) (sig := sig) rank).X.hom b) f) ≫
    pullback.fst (frameGroup (k := k) (sig := sig) rank).X.hom b = _
  simp only [Category.assoc]
  rw [groupBaseChangeComp_projection]
  rfl

/-- Pointwise comparison on every test scheme gives the native action diagram. -/
private theorem pullback_equivariant_of_points {S : Scheme.{u}} {G : Grp (Over S)}
    {X Y : Over S} (a : RightSchemeAction G X) (c : RightSchemeAction G Y) (i : X ≅ Y)
    (h : ∀ (V : Over S) (x : V ⟶ X) (g : V ⟶ G.X),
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

/-- The native torsor pullback action is restriction along the native group comparison. -/
private theorem torsor_baseChange_action {S T U : Scheme.{u}} {G : Grp (Over S)}
    {b : T ⟶ S} (Q : RightTorsor G (Over.mk b)) (f : U ⟶ T) :
    (Q.baseChange f).action =
      (Q.action.baseChange f).restrict (groupBaseChangeComp G b f).hom := rfl

/-- The actual frame-scheme comparison is an isomorphism of the native frame torsors. -/
def frameTorsorPullbackIso [Finite sig.SortType]
    {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) :
    RightTorsor.Iso (frameTorsor P rank ((schemeRealizationPullback P rank b f).obj E))
      ((frameTorsor P rank E).baseChange f) where
  iso := frameSchemePullbackIso P rank E f
  equivariant := by
    apply pullback_equivariant_of_points
      (frameAction P rank ((schemeRealizationPullback P rank b f).obj E))
      ((frameTorsor P rank E).baseChange f).action (frameSchemePullbackIso P rank E f)
    intro V x g
    apply (schemeOverBaseChangePoints (frameScheme P rank E) f V).injective
    apply (framePointOverEquiv P rank E ((Over.map f).obj V)).injective
    rw [torsor_baseChange_action, RightSchemeAction.restrict_points, RightSchemeAction.baseChange_points]
    rw [show (frameTorsor P rank E).action = frameAction P rank E from rfl]
    rw [frameAction_points, framePointAction_frames]
    simp only [Over.mk_hom]
    rw [frameGroupBaseChangePoints_pullbackComp,
      frameSchemePullbackIso_points, frameSchemePullbackIso_points,
      frameAction_points, framePointAction_frames]
    exact (pullbackFramesEquiv_actFrames P rank E f V _ _).symm


/-- Canonical carrier pullback comparisons are natural in actual realization isomorphisms. -/
theorem pullbackFramesEquiv_mapFrames {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (e : E ≅ F) (f : U ⟶ T) (V : Over U)
    (a : Frames P rank ((schemeRealizationPullback P rank b f).obj E) V.hom) :
    pullbackFramesEquiv P rank F f V
      (mapFrames P rank ((schemeRealizationPullback P rank b f).mapIso e) V.hom a) =
    mapFrames P rank e (V.hom ≫ f) (pullbackFramesEquiv P rank E f V a) := by
  funext s
  apply Iso.ext
  change ((a s).hom ≫ (Scheme.Modules.pullback V.hom).map
      ((Scheme.Modules.pullback f).map (e.hom.hom.onSort s))) ≫
      (Scheme.Modules.pullbackComp V.hom f).hom.app (F.obj.carrier s) =
    ((a s).hom ≫ (Scheme.Modules.pullbackComp V.hom f).hom.app (E.obj.carrier s)) ≫
      (Scheme.Modules.pullback (V.hom ≫ f)).map (e.hom.hom.onSort s)
  simp only [Category.assoc]
  exact congrArg ((a s).hom ≫ ·)
    ((Scheme.Modules.pullbackComp V.hom f).hom.naturality (e.hom.hom.onSort s))

end
end SHIGURE.RealizationFamilies.Quotient
