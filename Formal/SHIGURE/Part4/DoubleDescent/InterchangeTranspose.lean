import Formal.SHIGURE.Part4.DoubleDescent.InterchangeDouble
import Mathlib.CategoryTheory.Equivalence

/-! # Interchanging the directions in Definition 10.4

## Implementation notes

Transposition keeps the chart and every local map fixed. Only the two
transitions exchange roles. Requiring strict commutation of restrictions
would lose the four comparisons in (10.1), so we transport the equality
across the comparisons at its two endpoints. This also makes the second
transposition an inverse on the given families and their maps.
-/

noncomputable section
namespace SHIGURE.Transition.Grid
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]
  (K : Grid C D E H)

/-- Transport (10.1) to the other pair of endpoint restrictions. The two
remaining comparisons now identify the intermediate corners. -/
theorem mixed_transpose {X : C} (θ : K.p.obj X ≅ K.q.obj X) (η : K.r.obj X ≅ K.s.obj X)
    (h : K.Mixed θ η) : K.transpose.Mixed η θ := by
  apply (K.transpose.mixed_iff η θ).mpr
  change K.r'.map θ.hom ≫ K.left.tgt.inv.app X ≫ K.q'.map η.hom ≫ K.right.tgt.hom.app X =
    (K.left.src.inv.app X ≫ K.p'.map η.hom ≫ K.right.src.hom.app X) ≫ K.s'.map θ.hom
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
    Functor.comp_obj, Category.comp_id]
    using congrArg (fun f => K.left.src.inv.app X ≫ f ≫ K.right.tgt.hom.app X)
      ((K.mixed_iff θ η).mp h).symm

/-- Either direction can be used to test the mixed square of Definition 10.4. -/
theorem mixed_iff_transpose {X : C} (θ : K.p.obj X ≅ K.q.obj X) (η : K.r.obj X ≅ K.s.obj X) :
    K.Mixed θ η ↔ K.transpose.Mixed η θ :=
  ⟨K.mixed_transpose θ η, K.transpose.mixed_transpose η θ⟩

/-- Exchange the two transitions of Definition 10.4 on all structure maps. -/
def swap : K.Double ⥤ K.transpose.Double where
  obj A := ⟨A.obj, A.η, A.θ, K.mixed_transpose A.θ A.η A.mixed⟩
  map f := ⟨f.app, f.ver, f.hor⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The two orders in Theorem 10.6 use the same local family. -/
theorem swap_obj (A : K.Double) : (K.swap.obj A).obj = A.obj := rfl

/-- The horizontal transition after exchange is the given vertical one. -/
theorem swap_θ (A : K.Double) : (K.swap.obj A).θ = A.η := rfl

/-- The vertical transition after exchange is the given horizontal one. -/
theorem swap_η (A : K.Double) : (K.swap.obj A).η = A.θ := rfl

/-- Compatibility in both directions leaves the local maps unchanged. -/
theorem swap_map_app {A B : K.Double} (f : A ⟶ B) : (K.swap.map f).app = f.app := rfl

/-- Projection for testing the original vertical cocycle after exchange. -/
theorem swap_horizontal : K.swap ⋙ K.transpose.horizontal = K.vertical := rfl

/-- Projection for testing the original horizontal cocycle after exchange. -/
theorem swap_vertical : K.swap ⋙ K.transpose.vertical = K.horizontal := rfl

/-- The opposite exchange recovers the same double data and all their maps. -/
theorem swap_comp_swap : K.swap ⋙ K.transpose.swap = 𝟭 K.Double := rfl

/-- The change of order in (10.1) is an equivalence before imposing either cocycle. -/
theorem swap_isEquivalence : K.swap.IsEquivalence where
  faithful := ⟨fun {A B} _ _ h =>
    map_ext (congrArg (fun f : K.swap.obj A ⟶ K.swap.obj B => f.app) h)⟩
  full := ⟨fun {_ _} f => ⟨⟨f.app, f.ver, f.hor⟩, rfl⟩⟩
  essSurj := ⟨fun A => ⟨K.transpose.swap.obj A, ⟨Iso.refl A⟩⟩⟩

end SHIGURE.Transition.Grid
