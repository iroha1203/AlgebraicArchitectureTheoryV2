import Formal.SHIGURE.Part2.Quotient.SchemeTorsors
import Formal.SHIGURE.Part2.Quotient.GeneralLinearGeometry
import Formal.SHIGURE.Part2.Marked.MarkedRealizations
import Formal.SHIGURE.Part2.Quotient.FrameLocalCharts
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp_
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Limits.MorphismProperty

/-! # General linear schemes and frame torsors

The native frame group acts on the scheme representing carrier frames.
Local free charts give fppf trivializations of the actual right torsor.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section

open scoped CategoryTheory.MonObj

universe u

/-- The identity matrix gives a section, hence GL is surjective over its base. -/
theorem generalLinearScheme_surjective (k : CommRingCat.{u}) (n : ℕ) :
    Surjective (generalLinearScheme k n).X.hom := native_group_surjective _

/-- Points of a base-changed native group are points of the original
group with the composite structural map, by the actual pullback property. -/
def groupBaseChangePoints {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S)
    (U : Over T) :
    (U ⟶ (groupBaseChange G b).X) ≃ (Over.mk (U.hom ≫ b) ⟶ G.X) where
  toFun x := Over.homMk (x.left ≫ pullback.fst G.X.hom b) (by
    have hx : x.left ≫ pullback.snd G.X.hom b = U.hom := x.w
    change (x.left ≫ pullback.fst G.X.hom b) ≫ G.X.hom = U.hom ≫ b
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx])
  invFun x := Over.homMk (pullback.lift x.left U.hom x.w) (by
    change pullback.lift x.left U.hom x.w ≫ pullback.snd G.X.hom b = U.hom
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

/-- Base-changed group points respect precomposition of actual schemes over the base. -/
theorem groupBaseChangePoints_natural {S T : Scheme.{u}} (G : Grp (Over S))
    (b : T ⟶ S) {U V : Over T} (f : V ⟶ U) (x : U ⟶ (groupBaseChange G b).X) :
    groupBaseChangePoints G b V (f ≫ x) =
      Over.homMk (U := Over.mk (V.hom ≫ b)) (V := Over.mk (U.hom ≫ b)) f.left (by
        change f.left ≫ (U.hom ≫ b) = V.hom ≫ b
        rw [← Category.assoc]
        exact congrArg (fun a => a ≫ b) f.w) ≫
        groupBaseChangePoints G b U x := by
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

/-- The actual pullback-points correspondence retains native group
multiplication, by the native pullback tensorator projections. -/
theorem groupBaseChangePoints_mul {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S)
    (U : Over T) (x y : U ⟶ (groupBaseChange G b).X) :
    groupBaseChangePoints G b U (CartesianMonoidalCategory.lift x y ≫ MonObj.mul) =
      CartesianMonoidalCategory.lift (groupBaseChangePoints G b U x)
        (groupBaseChangePoints G b U y) ≫ MonObj.mul := by
  let F := Over.pullback b
  let K := (groupBaseChange G b).X
  have hm : (F.map (MonObj.mul : G.X ⊗ G.X ⟶ G.X)).left ≫ pullback.fst G.X.hom b =
      pullback.fst (G.X ⊗ G.X).hom b ≫ (MonObj.mul : G.X ⊗ G.X ⟶ G.X).left := by
    exact pullback.lift_fst _ _ _
  have hp : (CartesianMonoidalCategory.lift x y).left ≫
      (Functor.LaxMonoidal.μ F G.X G.X).left ≫ pullback.fst (G.X ⊗ G.X).hom b =
      (CartesianMonoidalCategory.lift (groupBaseChangePoints G b U x)
        (groupBaseChangePoints G b U y)).left := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.lift_left, pullback.lift_fst]
      change (CartesianMonoidalCategory.lift x y).left ≫
        (Functor.LaxMonoidal.μ (Over.pullback b) G.X G.X).left ≫
          pullback.fst (G.X ⊗ G.X).hom b ≫ pullback.fst G.X.hom G.X.hom =
          x.left ≫ pullback.fst G.X.hom b
      rw [Over.μ_pullback_left_fst_fst]
      exact pullback.lift_fst_assoc x.left y.left (x.w.trans y.w.symm) _
    · simp only [Category.assoc, Over.lift_left, pullback.lift_snd]
      change (CartesianMonoidalCategory.lift x y).left ≫
        (Functor.LaxMonoidal.μ (Over.pullback b) G.X G.X).left ≫
          pullback.fst (G.X ⊗ G.X).hom b ≫ pullback.snd G.X.hom G.X.hom =
          y.left ≫ pullback.fst G.X.hom b
      rw [Over.μ_pullback_left_fst_snd]
      exact pullback.lift_snd_assoc x.left y.left (x.w.trans y.w.symm) _
  apply Over.OverMorphism.ext
  change ((CartesianMonoidalCategory.lift x y).left ≫
    (Functor.LaxMonoidal.μ F G.X G.X).left ≫
      (F.map (MonObj.mul : G.X ⊗ G.X ⟶ G.X)).left) ≫ pullback.fst G.X.hom b =
      (CartesianMonoidalCategory.lift (groupBaseChangePoints G b U x)
        (groupBaseChangePoints G b U y)).left ≫ (MonObj.mul : G.X ⊗ G.X ⟶ G.X).left
  rw [Category.assoc, Category.assoc, hm]
  simpa only [Category.assoc] using
    congrArg (fun t => t ≫ (MonObj.mul : G.X ⊗ G.X ⟶ G.X).left) hp

/-- Base change preserves the actual group structures on all test points. -/
def groupBaseChangePointsMulEquiv {S T : Scheme.{u}} (G : Grp (Over S)) (b : T ⟶ S)
    (U : Over T) :
    (U ⟶ (groupBaseChange G b).X) ≃* (Over.mk (U.hom ≫ b) ⟶ G.X) where
  toEquiv := groupBaseChangePoints G b U
  map_mul' := groupBaseChangePoints_mul G b U

end

end SHIGURE.StackGeometry

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open scoped TensorProduct

noncomputable section

open scoped CategoryTheory.MonObj

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- Matrix-valued points of the finite-sort frame group, with actual
pullback of global coefficients on every scheme map. -/
private def frameGroupFunctor (rank : sig.SortType → ℕ) :
    (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom
    { toFun := fun a s => Matrix.GeneralLinearGroup.map f.unop.left.appTop.hom (a s)
      map_one' := by funext s; exact map_one _
      map_mul' := by intro a b; funext s; exact map_mul _ _ _ }
  map_id T := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    funext s
    change Matrix.GeneralLinearGroup.map (𝟙 T.unop.left : T.unop.left ⟶ T.unop.left).appTop.hom (a s) = a s
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    funext s
    change Matrix.GeneralLinearGroup.map (g.unop.left ≫ f.unop.left).appTop.hom (a s) = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
      Matrix.GeneralLinearGroup.map_comp]
    rfl

/-- The actual scheme product represents all frame-matrix families. -/
private def frameGroupRepresentation (rank : sig.SortType → ℕ) [Finite sig.SortType] :
    (frameGroupFunctor (k := k) rank ⋙ forget _).RepresentableBy
      (∏ᶜ fun s => (generalLinearScheme (CommRingCat.of k) (rank s)).X) where
  homEquiv {X} :=
    { toFun := fun a s => generalLinearSchemePoints (CommRingCat.of k) (rank s) X
        (a ≫ Pi.π (fun s => (generalLinearScheme (CommRingCat.of k) (rank s)).X) s)
      invFun := fun a => Pi.lift (fun s =>
        (generalLinearSchemePoints (CommRingCat.of k) (rank s) X).symm (a s))
      left_inv := fun a => by
        apply Pi.hom_ext
        intro s
        simp only [Pi.lift_π, Equiv.symm_apply_apply]
      right_inv := fun a => by
        funext s
        simp only [Pi.lift_π, Equiv.apply_symm_apply] }
  homEquiv_comp f a := by
    funext s
    change generalLinearSchemePoints (CommRingCat.of k) (rank s) _
      ((f ≫ a) ≫ Pi.π _ s) = Matrix.GeneralLinearGroup.map f.left.appTop.hom
        (generalLinearSchemePoints (CommRingCat.of k) (rank s) _ (a ≫ Pi.π _ s))
    rw [Category.assoc]
    exact generalLinearSchemePoints_natural (CommRingCat.of k) (rank s) f (a ≫ Pi.π _ s)

/-- The finite product of general linear groups in equation (6.4). -/
def frameGroup (rank : sig.SortType → ℕ) [Finite sig.SortType] : Grp (Over (Spec (CommRingCat.of k))) := by
  let X := ∏ᶜ fun s => (generalLinearScheme (CommRingCat.of k) (rank s)).X
  letI := GrpObj.ofRepresentableBy X (frameGroupFunctor (k := k) rank)
    (frameGroupRepresentation (k := k) rank)
  exact ⟨X⟩

/-- Each matrix factor is the actual GL group of the stated carrier rank. -/
def frameGroupPoints [Finite sig.SortType] (T : Over (Spec (CommRingCat.of k))) :
    (T ⟶ (frameGroup (k := k) (sig := sig) rank).X) ≃
      ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(T.left, ⊤) :=
  (frameGroupRepresentation (k := k) rank).homEquiv

/-- The finite GL-product representation is natural in every test scheme. -/
theorem frameGroupPoints_natural [Finite sig.SortType]
    {T U : Over (Spec (CommRingCat.of k))} (f : U ⟶ T)
    (x : T ⟶ (frameGroup (k := k) (sig := sig) rank).X) (s : sig.SortType) :
    frameGroupPoints rank U (f ≫ x) s =
      Matrix.GeneralLinearGroup.map f.left.appTop.hom (frameGroupPoints rank T x s) := by
  exact congrFun ((frameGroupRepresentation (k := k) rank).homEquiv_comp f x) s

/-- The frame-group representation preserves the actual group law on
all test-scheme morphisms, as inherited from representability in groups. -/
def frameGroupPointsMulEquiv [Finite sig.SortType]
    (T : Over (Spec (CommRingCat.of k))) :
    (T ⟶ (frameGroup (k := k) (sig := sig) rank).X) ≃*
      ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(T.left, ⊤) := by
  let X := ∏ᶜ fun s => (generalLinearScheme (CommRingCat.of k) (rank s)).X
  let F := frameGroupFunctor (k := k) rank
  let r := frameGroupRepresentation (k := k) rank
  letI := GrpObj.ofRepresentableBy X F r
  let e := yonedaGrpObjIsoOfRepresentableBy X F r
  exact
    { toEquiv := frameGroupPoints rank T
      map_mul' := fun x y => (e.hom.app (op T)).hom.map_mul x y }

/-- A base-change- and composition-stable morphism property is preserved
by finite relative products, including the empty relative product. -/
private theorem finite_relative_product_property (Q : MorphismProperty Scheme.{u})
    [Q.RespectsIso] [Q.IsStableUnderComposition]
    [Q.IsStableUnderBaseChange] (hid : ∀ X, Q (𝟙 X)) {S : Scheme.{u}} {I : Type u} [Finite I]
    (A : I → Over S) (hA : ∀ i, Q (A i).hom) : Q (∏ᶜ A).hom := by
  letI : Q.ContainsIdentities := ⟨hid⟩
  let W : ObjectProperty (Over S) := Q.overObj
  letI : W.IsClosedUnderBinaryProducts :=
    { limitsOfShape_le := by
        rintro Y ⟨p⟩
        let c := (Cones.postcompose (diagramIsoPair p.diag).hom).obj p.cone
        have hc : IsLimit c := (IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) p.cone).symm p.isLimit
        have hpb := Over.isPullback_of_binaryFan_isLimit c hc
        change Q Y.hom
        rw [show Y.hom = (BinaryFan.fst c).left ≫ (p.diag.obj ⟨WalkingPair.left⟩).hom from (BinaryFan.fst c).w.symm]
        exact Q.comp_mem _ _ (Q.of_isPullback hpb.flip (p.prop_diag_obj ⟨WalkingPair.right⟩))
          (p.prop_diag_obj ⟨WalkingPair.left⟩) }
  letI : W.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact W.prop_pi A hA

/-- Products of the native smooth GL schemes are smooth over any base ring. -/
theorem frameGroup_smooth [Finite sig.SortType] :
    Smooth (frameGroup (k := k) (sig := sig) rank).X.hom := by
  exact finite_relative_product_property (@Smooth) (fun _ => inferInstance)
    (fun s => (generalLinearScheme (CommRingCat.of k) (rank s)).X)
    (fun s => generalLinearScheme_smooth _ _)

/-- The finite product frame group is affine over its coefficient base. -/
theorem frameGroup_affine [Finite sig.SortType] :
    IsAffineHom (frameGroup (k := k) (sig := sig) rank).X.hom := by
  exact finite_relative_product_property (@IsAffineHom) (fun _ => inferInstance)
    (fun s => (generalLinearScheme (CommRingCat.of k) (rank s)).X)
    (fun s => generalLinearScheme_affine _ _)

/-- Over a chosen carrier frame the native pulled-back frame group
represents exactly all further carrier frames. The two actual scheme
pullbacks match the iterated group appearing in torsor trivializations. -/
def localFramePointEquiv [Finite sig.SortType]
    {T V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : V ⟶ T) (a : Frames P rank E f) (U : Over V) :
    (U ⟶ (groupBaseChange
      (groupBaseChange (frameGroup (k := k) (sig := sig) rank) b) f).X) ≃
        Frames P rank E (U.hom ≫ f) :=
  (groupBaseChangePoints _ f U).trans
    ((groupBaseChangePoints _ b (Over.mk (U.hom ≫ f))).trans
      ((frameGroupPoints rank (Over.mk ((U.hom ≫ f) ≫ b))).trans
        (frameCoordinates P rank E (U.hom ≫ f)
          (pullFrames P rank E f U.hom a)).symm))

end

end SHIGURE.RealizationFamilies.Quotient
