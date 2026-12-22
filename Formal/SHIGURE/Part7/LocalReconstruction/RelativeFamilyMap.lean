import Formal.SHIGURE.Part3.ConstrainedChanges.EquivalentFiberFamily
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Vertical

/-! # Reading all the arrows between solution fibers (Theorem 22.5)

The Cat universes of two presentations can differ. We apply the actual
family comparison of Chapter 8, retaining the comparison for each input
arrow. The inverse on each Hom keeps that input arrow exactly and lifts
the remaining comparison in the target fiber.

## Implementation notes

Factor an arrow of the Grothendieck construction into its input arrow and a vertical
comparison as in Construction 20.5. A pointwise bijection on objects alone would give
no comparison for changing inputs and would miss the composition in Theorem 22.5.
-/

noncomputable section

universe b h u v w z

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

namespace FamilyMap

variable {U : Type b} [Category.{h} U]
  {F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}}
  {G : Pseudofunctor (LocallyDiscrete U) Cat.{z,w}}
  (A : FamilyComparison F G)

/-- The comparison over an arbitrary input arrow uses the naturality
isomorphism in the direction from transport to reading. -/
def component {a b : U} (τ : a ⟶ b) {x : F.obj ⟨a⟩} {y : F.obj ⟨b⟩}
    (t : (F.map τ.toLoc).toFunctor.obj x ⟶ y) :
    (G.map τ.toLoc).toFunctor.obj ((A.app a).obj x) ⟶ (A.app b).obj y :=
  (A.naturality τ).inv.app x ≫ (A.app b).map t

/-- The family unit law sends the lift of an identity to the prescribed unit in the target
fiber. -/
theorem unit (a : U) (x : F.obj ⟨a⟩) :
    component A (𝟙 a) ((Cat.Hom.toNatIso (F.mapId ⟨a⟩)).hom.app x) =
      (Cat.Hom.toNatIso (G.mapId ⟨a⟩)).hom.app ((A.app a).obj x) := by
  rw [component,← A.unit,Iso.inv_hom_id_app_assoc]

/-- The family compositor carries the two successive vertical comparisons to their composite
in Construction 20.5. -/
theorem composition {a b c : U} (τ : a ⟶ b) (σ : b ⟶ c)
    {x : F.obj ⟨a⟩} {y : F.obj ⟨b⟩} {z : F.obj ⟨c⟩}
    (t : (F.map τ.toLoc).toFunctor.obj x ⟶ y)
    (s : (F.map σ.toLoc).toFunctor.obj y ⟶ z) :
    component A (τ ≫ σ) ((Cat.Hom.toNatIso (F.mapComp τ.toLoc σ.toLoc)).hom.app x ≫
      (F.map σ.toLoc).toFunctor.map t ≫ s) =
    (Cat.Hom.toNatIso (G.mapComp τ.toLoc σ.toLoc)).hom.app ((A.app a).obj x) ≫
      (G.map σ.toLoc).toFunctor.map (component A τ t) ≫ component A σ s := by
  have n := (A.naturality σ).inv.naturality t
  dsimp only [CategoryTheory.Functor.comp_map] at n
  unfold component
  rw [← cancel_epi ((A.naturality (τ ≫ σ)).hom.app x),Iso.hom_inv_id_app_assoc,
    reassoc_of% A.composition τ σ x]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← (G.map σ.toLoc).toFunctor.map_comp_assoc ((A.naturality τ).hom.app x),
    Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id,Category.id_comp,reassoc_of% n,Iso.hom_inv_id_app_assoc]

/-- Reading on the Grothendieck categories of all solutions. -/
def total : Grothendieck F ⥤ Grothendieck G where
  obj x := ⟨x.base,(A.app x.base).obj x.fiber⟩
  map f := ⟨f.base,component A f.base f.fiber⟩
  map_id x := by
    refine SolutionFamily.hom_ext ?baseEq ?_
    case baseEq => rfl
    rw [eqToHom_refl,Category.id_comp]
    exact unit A x.base x.fiber
  map_comp f g := by
    refine SolutionFamily.hom_ext ?baseEq ?_
    case baseEq => rfl
    rw [eqToHom_refl,Category.id_comp]
    exact composition A f.base g.base f.fiber g.fiber

/-- The total functor lies over the same projection to the category of inputs. -/
theorem projection : total A ⋙ Grothendieck.forget G = Grothendieck.forget F := rfl

/-- The map on a particular solution arrow keeps its original input component. -/
theorem base {x y : Grothendieck F} (f : x ⟶ y) : ((total A).map f).base = f.base := rfl

/-- The reading of a chosen push is the given comparison, even for a
noninvertible coefficient arrow. -/
theorem push (x : Grothendieck F) {b : U} (τ : x.base ⟶ b) :
    ((total A).map (pushHom x τ)).fiber = (A.naturality τ).inv.app x.fiber := by
  change (A.naturality τ).inv.app x.fiber ≫ (A.app b).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

variable [∀ a : U, (A.app a).IsEquivalence]

/-- Only a fiber comparison is inverted, never the input map. -/
def fullyFaithful : (total A).FullyFaithful where
  preimage {x y} f :=
    ⟨f.base,(A.app y.base).preimage ((A.naturality f.base).hom.app x.fiber ≫ f.fiber)⟩
  map_preimage {x y} f := by
    refine SolutionFamily.hom_ext ?baseEq ?_
    case baseEq => rfl
    rw [eqToHom_refl,Category.id_comp]
    change (A.naturality f.base).inv.app x.fiber ≫ (A.app y.base).map
      ((A.app y.base).preimage ((A.naturality f.base).hom.app x.fiber ≫ f.fiber)) = _
    rw [CategoryTheory.Functor.map_preimage,Iso.inv_hom_id_app_assoc]
  preimage_map {x y} f := by
    refine SolutionFamily.hom_ext ?baseEq ?_
    case baseEq => rfl
    rw [eqToHom_refl,Category.id_comp]
    change (A.app y.base).preimage ((A.naturality f.base).hom.app x.fiber ≫
      (A.naturality f.base).inv.app x.fiber ≫ (A.app y.base).map f.fiber) = _
    rw [Iso.hom_inv_id_app_assoc,CategoryTheory.Functor.preimage_map]

/-- Each local object lifts over the very same input, using a vertical
isomorphism supplied by the fiber comparison. -/
theorem isEquivalence : (total A).IsEquivalence where
  full := (fullyFaithful A).full
  faithful := (fullyFaithful A).faithful
  essSurj := ⟨fun y => ⟨⟨y.base,(A.app y.base).objPreimage y.fiber⟩,
    ⟨(atInput G y.base).mapIso ((A.app y.base).objObjPreimageIso y.fiber)⟩⟩⟩

end FamilyMap

end SHIGURE.Reconstruction.Relative
