import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceBaseGeometry
import Formal.SHIGURE.Part2.Schemes.DescentPullHom

/-! # Actual structural arrows over the two atlas legs

The common test uses the first structural point. The original structural
isomorphism supplies its second arrow, with all pseudofunctor constraints.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualRelationArrows
open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
universe u

/-- The canonical factorization through a cartesian lift recomposes to the given structural
arrow. -/
private theorem homCartesianLift_fac {C : Type*} [Category* C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {X Y : C}
    (x : F.obj (.mk (op X))) (f : Y ⟶ X) {T : CoGrothendieck F}
    (g : T.base ⟶ Y) (h : T ⟶ (⟨X, x⟩ : CoGrothendieck F))
    [Functor.IsHomLift (CoGrothendieck.forget F) (g ≫ f) h] :
    CoGrothendieck.homCartesianLift f g h ≫ CoGrothendieck.cartesianLift x f = h := by
  exact CoGrothendieck.Hom.ext _ _
    (by simpa using IsHomLift.fac (CoGrothendieck.forget F) (g ≫ f) h)
    (by simp [← Cat.Hom₂.comp_app])

variable {F : StackGeometry.SchemePF.{u}} {X Y W Xi Xj : Scheme.{u}}
    (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (u : W ⟶ Y)

/-- The common structural point is pulled from the first original leg. -/
abbrev commonTest : CoGrothendieck F := CoGrothendieck.domainCartesianLift x (u ≫ a)

/-- The original structural isomorphism gives the second atlas arrow. -/
def targetAtlasArrow : commonTest x a u ⟶ (⟨X, x⟩ : CoGrothendieck F) where
  base := u ≫ b
  fiber := pullHom α.hom u (u ≫ a) (u ≫ b) rfl rfl

/-- The second structural arrow retains its actual scheme base. -/
theorem targetAtlasArrow_base : (targetAtlasArrow x a b α u).base = u ≫ b := rfl

/-- The first common-cover leg lifts to the original component point. -/
def leftArrow (fi : Xi ⟶ X) (l : W ⟶ Xi) (hl : l ≫ fi = u ≫ a) :
    commonTest x a u ⟶ CoGrothendieck.domainCartesianLift x fi := by
  haveI : Functor.IsHomLift (CoGrothendieck.forget F) (l ≫ fi)
      (CoGrothendieck.cartesianLift x (u ≫ a)) := by
    rewrite [hl]
    infer_instance
  exact CoGrothendieck.homCartesianLift fi l (CoGrothendieck.cartesianLift x (u ≫ a))

/-- The second common-cover leg lifts through the original structural isomorphism. -/
def rightArrow (fj : Xj ⟶ X) (r : W ⟶ Xj) (hr : r ≫ fj = u ≫ b) :
    commonTest x a u ⟶ CoGrothendieck.domainCartesianLift x fj := by
  haveI : Functor.IsHomLift (CoGrothendieck.forget F) (r ≫ fj)
      (targetAtlasArrow x a b α u) := by
    rewrite [hr]
    exact Functor.IsHomLift.map (targetAtlasArrow x a b α u)
  exact CoGrothendieck.homCartesianLift fj r (targetAtlasArrow x a b α u)

/-- The first component arrow has the original first common-cover leg as base. -/
theorem leftArrow_base (fi : Xi ⟶ X) (l : W ⟶ Xi) (hl : l ≫ fi = u ≫ a) :
    (leftArrow x a u fi l hl).base = l := rfl

/-- The second component arrow has the original second common-cover leg as base. -/
theorem rightArrow_base (fj : Xj ⟶ X) (r : W ⟶ Xj) (hr : r ≫ fj = u ≫ b) :
    (rightArrow x a b α u fj r hr).base = r := rfl

/-- The first component arrow recovers the actual first atlas arrow. -/
theorem leftArrow_atlas (fi : Xi ⟶ X) (l : W ⟶ Xi) (hl : l ≫ fi = u ≫ a) :
    leftArrow x a u fi l hl ≫ CoGrothendieck.cartesianLift x fi =
      CoGrothendieck.cartesianLift x (u ≫ a) := by
  haveI : Functor.IsHomLift (CoGrothendieck.forget F) (l ≫ fi)
      (CoGrothendieck.cartesianLift x (u ≫ a)) := by rewrite [hl]; infer_instance
  exact homCartesianLift_fac x fi (T := commonTest x a u) l (CoGrothendieck.cartesianLift x (u ≫ a))

/-- The second component arrow recovers the actual structural-isomorphism atlas arrow. -/
theorem rightArrow_atlas (fj : Xj ⟶ X) (r : W ⟶ Xj) (hr : r ≫ fj = u ≫ b) :
    rightArrow x a b α u fj r hr ≫ CoGrothendieck.cartesianLift x fj =
      targetAtlasArrow x a b α u := by
  haveI : Functor.IsHomLift (CoGrothendieck.forget F) (r ≫ fj)
      (targetAtlasArrow x a b α u) := by
    rewrite [hr]
    exact Functor.IsHomLift.map (targetAtlasArrow x a b α u)
  exact homCartesianLift_fac x fj (T := commonTest x a u) r (targetAtlasArrow x a b α u)

end SHIGURE.StackQuantities.ResidualRelationArrows
