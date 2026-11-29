import Formal.SHIGURE.Part2.Quotient.FrameActions
import Formal.SHIGURE.Part2.Quotient.FrameSchemePoints
import Formal.SHIGURE.Part2.Quotient.SchemePointActions

/-! # The actual carrier-frame torsor

The finite native general linear group acts on the representing frame
scheme by precomposition, with the original free charts as trivializations.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
noncomputable section
universe u

/-- Actual test morphisms into a pulled-back relative scheme are the
original morphisms with their composite structural map. -/
def schemeOverBaseChangePoints {S T : Scheme.{u}} (X : Over S) (f : T ⟶ S) (U : Over T) :
    (U ⟶ schemeOverBaseChange X f) ≃ ((Over.map f).obj U ⟶ X) where
  toFun x := Over.homMk (x.left ≫ pullback.fst X.hom f) (by
    have hx : x.left ≫ pullback.snd X.hom f = U.hom := x.w
    change (x.left ≫ pullback.fst X.hom f) ≫ X.hom = U.hom ≫ f
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx])
  invFun x := Over.homMk (pullback.lift x.left U.hom x.w) (by
    exact pullback.lift_snd _ _ _)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.homMk_left, pullback.lift_fst]
    · simp only [Over.homMk_left, pullback.lift_snd]
      exact x.w.symm
  right_inv x := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

/-- Reading pulled-back scheme points commutes with every test map. -/
theorem schemeOverBaseChangePoints_natural {S T : Scheme.{u}} (X : Over S) (f : T ⟶ S)
    {U V : Over T} (g : V ⟶ U) (x : U ⟶ schemeOverBaseChange X f) :
    schemeOverBaseChangePoints X f V (g ≫ x) =
      (Over.map f).map g ≫ schemeOverBaseChangePoints X f U x := by
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

/-- Pullback of the actual native action is the original action on all
base-changed test points, via the actual scheme fiber-product correspondence. -/
theorem RightSchemeAction.baseChange_points {S T : Scheme.{u}} {G : Grp (Over S)}
    {X : Over S} (a : RightSchemeAction G X) (f : T ⟶ S) (U : Over T)
    (x : U ⟶ schemeOverBaseChange X f) (g : U ⟶ (groupBaseChange G f).X) :
    schemeOverBaseChangePoints X f U
      (CartesianMonoidalCategory.lift x g ≫ (a.baseChange f).action) =
      CartesianMonoidalCategory.lift (schemeOverBaseChangePoints X f U x)
        (schemeOverBaseChangePoints G.X f U g) ≫ a.action := by
  let F := Over.pullback f
  have hm : (F.map a.action).left ≫ pullback.fst X.hom f =
      pullback.fst (X ⊗ G.X).hom f ≫ a.action.left := by
    exact pullback.lift_fst _ _ _
  have hp : (CartesianMonoidalCategory.lift x g).left ≫
      (Functor.LaxMonoidal.μ F X G.X).left ≫ pullback.fst (X ⊗ G.X).hom f =
      (CartesianMonoidalCategory.lift (schemeOverBaseChangePoints X f U x)
        (schemeOverBaseChangePoints G.X f U g)).left := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.lift_left, pullback.lift_fst]
      change (CartesianMonoidalCategory.lift x g).left ≫
        (Functor.LaxMonoidal.μ (Over.pullback f) X G.X).left ≫
          pullback.fst (X ⊗ G.X).hom f ≫ pullback.fst X.hom G.X.hom =
          x.left ≫ pullback.fst X.hom f
      rw [Over.μ_pullback_left_fst_fst]
      exact pullback.lift_fst_assoc x.left g.left (x.w.trans g.w.symm) _
    · simp only [Category.assoc, Over.lift_left, pullback.lift_snd]
      change (CartesianMonoidalCategory.lift x g).left ≫
        (Functor.LaxMonoidal.μ (Over.pullback f) X G.X).left ≫
          pullback.fst (X ⊗ G.X).hom f ≫ pullback.snd X.hom G.X.hom =
          g.left ≫ pullback.fst G.X.hom f
      rw [Over.μ_pullback_left_fst_snd]
      exact pullback.lift_snd_assoc x.left g.left (x.w.trans g.w.symm) _
  apply Over.OverMorphism.ext
  change ((CartesianMonoidalCategory.lift x g).left ≫
    (Functor.LaxMonoidal.μ F X G.X).left ≫ (F.map a.action).left) ≫ pullback.fst X.hom f =
      (CartesianMonoidalCategory.lift (schemeOverBaseChangePoints X f U x)
        (schemeOverBaseChangePoints G.X f U g)).left ≫ a.action.left
  rw [Category.assoc, Category.assoc, hm]
  simpa only [Category.assoc] using congrArg (fun t => t ≫ a.action.left) hp

end
end SHIGURE.StackGeometry

namespace SHIGURE.Copying

open AlgebraicGeometry CategoryTheory Opposite StackGeometry
noncomputable section
universe u

/-- The evaluated relative representation reads the original relative
point through its fixed representing sheaf isomorphism. -/
theorem RelativeRepresentation.pointEquiv_apply {S : Scheme.{u}} {F : ZariskiSheaf S}
    (R : RelativeRepresentation F) (U : Over S) (x : U ⟶ R.space) :
    R.pointEquiv U x = R.points.hom.val.app (op U)
      ((relativePointsEquiv S U R.space).symm x) := rfl

/-- The representing point equivalence commutes with actual coefficient
base change through the original fiber-product projection. -/
theorem RelativeRepresentation.pointEquiv_baseChange {S T : Scheme.{u}} {F : ZariskiSheaf S}
    (R : RelativeRepresentation F) (f : T ⟶ S) (U : Over T)
    (x : U ⟶ schemeOverBaseChange R.space f) :
    (R.baseChange f).pointEquiv U x =
      R.pointEquiv ((Over.map f).obj U) (schemeOverBaseChangePoints R.space f U x) := by
  rfl

end
end SHIGURE.Copying

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open CategoryTheory.MonoidalCategory
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- The right action on all actual frame-scheme test points precomposes
the represented carrier frames by the invertible matrix families. -/
def framePointAction [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (U : Over T)
    (x : U ⟶ frameScheme P rank E)
    (g : U ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X) :
    U ⟶ frameScheme P rank E :=
  (framePointOverEquiv P rank E U).symm
    (actFrames P rank E U.hom (framePointOverEquiv P rank E U x)
      (frameGroupBaseChangePointsMulEquiv rank b U g))

/-- Reading the action point retains its original pointwise frame action. -/
theorem framePointAction_frames [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (U : Over T)
    (x : U ⟶ frameScheme P rank E)
    (g : U ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X) :
    framePointOverEquiv P rank E U (framePointAction P rank E U x g) =
      actFrames P rank E U.hom (framePointOverEquiv P rank E U x)
        (frameGroupBaseChangePointsMulEquiv rank b U g) :=
  (framePointOverEquiv P rank E U).apply_symm_apply _

/-- The actual pointwise action commutes with precomposition by every test map. -/
private theorem framePointAction_natural [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    {U V : Over T} (f : V ⟶ U) (x : U ⟶ frameScheme P rank E)
    (g : U ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X) :
    framePointAction P rank E V (f ≫ x) (f ≫ g) = f ≫ framePointAction P rank E U x g := by
  apply (framePointOverEquiv P rank E V).injective
  rw [framePointAction_frames, framePointOverEquiv_natural, framePointOverEquiv_natural,
    framePointAction_frames]
  have hg : frameGroupBaseChangePointsMulEquiv rank b V (f ≫ g) =
      fun s => Matrix.GeneralLinearGroup.map f.left.appTop.hom
        (frameGroupBaseChangePointsMulEquiv rank b U g s) :=
    funext fun s => frameGroupBaseChangePoints_natural rank b f g s
  rw [hg]
  exact (actFrames_pullback P rank E f (framePointOverEquiv P rank E U x)
    (frameGroupBaseChangePointsMulEquiv rank b U g)).symm

/-- The native group unit fixes every frame-scheme test point. -/
private theorem framePointAction_one [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (U : Over T) (x : U ⟶ frameScheme P rank E) :
    framePointAction P rank E U x
      (CartesianMonoidalCategory.toUnit U ≫ MonObj.one) = x := by
  apply (framePointOverEquiv P rank E U).injective
  rw [framePointAction_frames]
  change actFrames P rank E U.hom (framePointOverEquiv P rank E U x)
    (frameGroupBaseChangePointsMulEquiv rank b U 1) = _
  rw [map_one, actFrames_one]

/-- The native group multiplication has the original pointwise right action order. -/
private theorem framePointAction_mul [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (U : Over T) (x : U ⟶ frameScheme P rank E)
    (g h : U ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X) :
    framePointAction P rank E U x (CartesianMonoidalCategory.lift g h ≫ MonObj.mul) =
      framePointAction P rank E U (framePointAction P rank E U x g) h := by
  apply (framePointOverEquiv P rank E U).injective
  rw [framePointAction_frames, framePointAction_frames, framePointAction_frames]
  change actFrames P rank E U.hom (framePointOverEquiv P rank E U x)
    (frameGroupBaseChangePointsMulEquiv rank b U (g * h)) = _
  rw [map_mul, actFrames_mul]

/-- The right action on the representing frame scheme precomposes
frames by their free-coordinate automorphisms. -/
def frameAction [Finite sig.SortType] {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    RightSchemeAction (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b)
      (frameScheme P rank E) :=
  RightSchemeAction.ofPoints _ _ (framePointAction P rank E)
    (framePointAction_natural P rank E) (framePointAction_one P rank E)
    (framePointAction_mul P rank E)

/-- The native action on every actual pair of test points is exactly
the action used to construct the frame scheme's right action. -/
theorem frameAction_points [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (U : Over T) (x : U ⟶ frameScheme P rank E)
    (g : U ⟶ (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b).X) :
    CartesianMonoidalCategory.lift x g ≫ (frameAction P rank E).action =
      framePointAction P rank E U x g := by
  change CartesianMonoidalCategory.lift x g ≫
    framePointAction P rank E _ (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _) = _
  rw [← framePointAction_natural]
  simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]

end

end SHIGURE.RealizationFamilies.Quotient
