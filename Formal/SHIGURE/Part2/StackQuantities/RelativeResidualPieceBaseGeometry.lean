import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCore

/-! # Structural arrows on the original common-cover double overlaps

The overlap point is pulled from the original atlas point. Both projections
are actual CoGrothendieck arrows, including their composition constraints.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceBaseGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u

/-- The structural arrow factored through the Cartesian lift recovers the
original arrow when composed with that lift. -/
private theorem homCartesianLift_comp {S : Type*} [Category* S]
    {F : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat} {X Y : S}
    (x : F.obj (.mk (op X))) (f : Y ⟶ X) {T : CoGrothendieck F}
    (g : T.base ⟶ Y) (a : T ⟶ (⟨X, x⟩ : CoGrothendieck F))
    [Functor.IsHomLift (CoGrothendieck.forget F) (g ≫ f) a] :
    CoGrothendieck.homCartesianLift f g a ≫ CoGrothendieck.cartesianLift x f = a := by
  exact CoGrothendieck.Hom.ext _ _
    (by simpa using IsHomLift.fac (CoGrothendieck.forget F) (g ≫ f) a)
    (by simp [← Cat.Hom₂.comp_app])

variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    (x : F.obj (.mk (op X))) (cover : FppfCover.{u,u} X)

/-- The actual structural point on the original double overlap. -/
abbrev overlapTest (i j : cover.I₀) : CoGrothendieck F :=
  CoGrothendieck.domainCartesianLift x
    (pullback.fst (cover.f i) (cover.f j) ≫ cover.f i)

/-- The first original cover projection as an actual structural arrow. -/
def overlapLeft (i j : cover.I₀) : overlapTest x cover i j ⟶
    CoGrothendieck.domainCartesianLift x (cover.f i) :=
  CoGrothendieck.homCartesianLift (cover.f i) (pullback.fst (cover.f i) (cover.f j))
    (CoGrothendieck.cartesianLift x (pullback.fst (cover.f i) (cover.f j) ≫ cover.f i))

/-- The second original cover projection uses the actual commuting base square. -/
def overlapRight (i j : cover.I₀) : overlapTest x cover i j ⟶
    CoGrothendieck.domainCartesianLift x (cover.f j) := by
  let a := CoGrothendieck.cartesianLift x (pullback.fst (cover.f i) (cover.f j) ≫ cover.f i)
  haveI : Functor.IsHomLift (CoGrothendieck.forget F)
      (pullback.snd (cover.f i) (cover.f j) ≫ cover.f j) a := by
    rewrite [← pullback.condition]
    exact Functor.IsHomLift.map a
  exact CoGrothendieck.homCartesianLift (cover.f j) (pullback.snd (cover.f i) (cover.f j)) a

/-- The first structural arrow is over the actual first scheme projection. -/
theorem overlapLeft_base (i j : cover.I₀) :
    (overlapLeft x cover i j).base = pullback.fst (cover.f i) (cover.f j) := rfl

/-- The second structural arrow is over the actual second scheme projection. -/
theorem overlapRight_base (i j : cover.I₀) :
    (overlapRight x cover i j).base = pullback.snd (cover.f i) (cover.f j) := rfl

/-- The first projection recovers the original pullback of the atlas point. -/
theorem overlapLeft_atlas (i j : cover.I₀) :
    overlapLeft x cover i j ≫ CoGrothendieck.cartesianLift x (cover.f i) =
      CoGrothendieck.cartesianLift x (pullback.fst (cover.f i) (cover.f j) ≫ cover.f i) :=
  homCartesianLift_comp x (cover.f i) _ _

/-- Both original cover projections lie over exactly the same structural arrow. -/
theorem overlapRight_atlas (i j : cover.I₀) :
    overlapRight x cover i j ≫ CoGrothendieck.cartesianLift x (cover.f j) =
      CoGrothendieck.cartesianLift x (pullback.fst (cover.f i) (cover.f j) ≫ cover.f i) := by
  haveI : Functor.IsHomLift (CoGrothendieck.forget F)
      (pullback.snd (cover.f i) (cover.f j) ≫ cover.f j)
      (CoGrothendieck.cartesianLift x (pullback.fst (cover.f i) (cover.f j) ≫ cover.f i)) := by
    rewrite [← pullback.condition]
    infer_instance
  unfold overlapRight
  exact homCartesianLift_comp x (cover.f j) _ _

end SHIGURE.StackQuantities.ResidualPieceBaseGeometry
