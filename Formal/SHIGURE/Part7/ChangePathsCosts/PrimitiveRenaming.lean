import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathComparisons

/-! # Bijections of primitive names in Proposition E.7

## Implementation notes

Names carry the object bijection and the independent bijections of comparison
arrows between two fixed objects. Preservation of composition is tested
separately. It implies preservation of identities by cancellation. Inverting the
two bijections gives the inverse functor, with transport only along the two
equalities of object names. There is no input functor on path groupoids.

For a model category the primitive names concern its core. This avoids requiring
a bijection on all noninvertible semantic arrows. Each actual one-step change,
including a noninvertible one, is represented in the witnessed rule groupoid.
-/

namespace SHIGURE.PathCostComparison

open CategoryTheory SHIGURE.SemanticChanges

universe u v w z c ch d dh

/-- Primitive object names and the names of all comparison arrows between each pair. -/
structure Names (X : Type u) [Groupoid.{v} X] (Y : Type w) [Groupoid.{z} Y] where
  /-- The two-sided change of object names. -/
  obj : X ≃ Y
  /-- The two-sided change of comparison names, with their original endpoints. -/
  arrows : ∀ x y : X, (x ⟶ y) ≃ (obj x ⟶ obj y)

namespace Names

variable {X : Type u} [Groupoid.{v} X] {Y : Type w} [Groupoid.{z} Y] (N : Names X Y)

/-- Rename an individual comparison by the bijection at its actual endpoints. -/
def map {x y : X} (f : x ⟶ y) : N.obj x ⟶ N.obj y := N.arrows x y f

/-- The inverse lookup uses just the inverse names and transport of endpoints. -/
def unmap {x y : Y} (f : x ⟶ y) : N.obj.symm x ⟶ N.obj.symm y :=
  (N.arrows _ _).symm (eqToHom (N.obj.apply_symm_apply x) ≫ f ≫
    eqToHom (N.obj.apply_symm_apply y).symm)

/-- No two original comparisons receive the same name. -/
theorem map_injective {x y : X} : Function.Injective (N.map : (x ⟶ y) → _) :=
  (N.arrows x y).injective

/-- Readback of the inverse lookup, with both changes of endpoint displayed. -/
theorem map_unmap {x y : Y} (f : x ⟶ y) :
    N.map (N.unmap f) = eqToHom (N.obj.apply_symm_apply x) ≫ f ≫
      eqToHom (N.obj.apply_symm_apply y).symm :=
  (N.arrows _ _).apply_symm_apply _

variable (hc : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z), N.map (f ≫ g) = N.map f ≫ N.map g)

include hc

/-- In a groupoid a composition-preserving bijection must take identities to identities. -/
theorem map_id (x : X) : N.map (𝟙 x) = 𝟙 (N.obj x) := by
  apply (cancel_epi (N.map (𝟙 x))).mp
  rw [← hc, Category.id_comp, Category.comp_id]

/-- The given primitive bijections define the forward functor. -/
def functor : X ⥤ Y where
  obj := N.obj
  map := N.map
  map_id := N.map_id hc
  map_comp := hc

/-- The inverse functor uses the explicit inverse bijections even on nontrivial automorphisms. -/
def inverse : Y ⥤ X where
  obj := N.obj.symm
  map := N.unmap
  map_id x := by
    apply N.map_injective
    rw [map_unmap, map_id N hc]
    simp
  map_comp f g := by
    apply N.map_injective
    rw [hc, map_unmap, map_unmap, map_unmap]
    simp

/-- Each primitive arrow bijection is exactly the full faithfulness equivalence. -/
def fullyFaithful : (N.functor hc).FullyFaithful where
  preimage := (N.arrows _ _).symm
  map_preimage _ := (N.arrows _ _).apply_symm_apply _
  preimage_map _ := (N.arrows _ _).symm_apply_apply _

/-- The target round trip uses the equality coming from the original object bijection. -/
def counit : N.inverse hc ⋙ N.functor hc ≅ 𝟭 Y :=
  NatIso.ofComponents (fun y => eqToIso (N.obj.apply_symm_apply y)) (by
    intro x y f
    change N.map (N.unmap f) ≫ eqToHom (N.obj.apply_symm_apply y) =
      eqToHom (N.obj.apply_symm_apply x) ≫ f
    rw [map_unmap]
    simp)

/-- Lift the inverse of the counit across the primitive arrow bijections. -/
def unit : 𝟭 X ≅ N.functor hc ⋙ N.inverse hc :=
  ((N.fullyFaithful hc).whiskeringRight _).preimageIso
    ((N.functor hc).isoWhiskerLeft (N.counit hc).symm)

/-- Proposition E.7. The original composition-preserving changes of names
construct the equivalence and its inverse on the two groupoids. -/
def equivalence : X ≌ Y :=
  CategoryTheory.Equivalence.mk (N.functor hc) (N.inverse hc) (N.unit hc) (N.counit hc)

/-- The inverse equivalence sends each object back through the inverse name change. -/
theorem equivalence_inverse_obj (y : Y) : (N.equivalence hc).inverse.obj y = N.obj.symm y := rfl

/-- Every comparison, including each distinct automorphism, uses its given name. -/
theorem equivalence_map {x y : X} (f : x ⟶ y) :
    (N.equivalence hc).functor.map f = N.arrows x y f := rfl

end Names

variable {C : Type c} [Category.{ch} C] {D : Type d} [Category.{dh} D]
    {E : Type u} [Groupoid.{v} E] {V : Type w} [Groupoid.{z} V]

/-- The state and witnessed rule names, with their two primitive endpoint
identifications. The endpoint comparison equations are checked separately. -/
structure Renaming (F : E ⥤ ChangeGroupoid C) (H : V ⥤ ChangeGroupoid D) where
  /-- States and all isomorphisms between states. -/
  states : Names (ModelGroupoid C) (ModelGroupoid D)
  /-- One-step records and all their comparisons, including witnesses. -/
  steps : Names E V
  /-- Identify the renamed source with the source of the renamed rule. -/
  src : ∀ e, states.obj ((F ⋙ source C).obj e) ⟶ (H ⋙ source D).obj (steps.obj e)
  /-- Identify the target of the renamed rule with the renamed target. -/
  tgt : ∀ e, (H ⋙ target D).obj (steps.obj e) ⟶ states.obj ((F ⋙ target C).obj e)

end SHIGURE.PathCostComparison
