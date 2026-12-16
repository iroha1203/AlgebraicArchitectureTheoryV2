import Formal.SHIGURE.Part4.DoubleDescent.CopyReadFunctor

/-! # Reading and lifting the transition isomorphisms of §10.1

## Implementation notes

On an overlap the native comparison comes from evaluating both directions
at the same point. Its inverse laws use composition at that point, so this
construction applies even when the transition varies between components.
Copying a native comparison back to the scheme uses the Chapter 4 functor.
-/

noncomputable section
namespace SHIGURE.CopyRead
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}
variable {A B C : Models U}

/-- For the diagonal transition in §10.1, `atPoint` recovers the native identity. -/
theorem atPoint_id (x : S) (A : Models U) : atPoint x (𝟙 (copied S A)) = 𝟙 A := by
  apply Models.hom_ext
  intro s h z
  exact congrFun (atPoint_onSort x (𝟙 (copied S A)) ⟨s, h⟩) z

/-- Reading both arrows at the same point carries the §10.1 cocycle to native models. -/
theorem atPoint_comp (x : S) (f : copied S A ⟶ copied S B) (g : copied S B ⟶ copied S C) :
    atPoint x (f ≫ g) = atPoint x f ≫ atPoint x g := by
  rw [atPoint, ConstSplit.native_comp]
  exact (ordinary U).fullyFaithfulFunctor.preimage_comp (X := A) (Y := B) (Z := C)
    (ObjectProperty.homMk (ConstSplit.native f x)) (ObjectProperty.homMk (ConstSplit.native g x))

/-- Evaluate a transition on a split overlap of §10.1 in the Chapter 3 model category. -/
def pointIso (x : S) (e : copied S A ≅ copied S B) : A ≅ B where
  hom := atPoint x e.hom
  inv := atPoint x e.inv
  hom_inv_id := by rw [← atPoint_comp, e.hom_inv_id, atPoint_id]
  inv_hom_id := by rw [← atPoint_comp, e.inv_hom_id, atPoint_id]

/-- The forward comparison of `pointIso` reads the given forward arrow in §10.1. -/
theorem pointIso_hom (x : S) (e : copied S A ≅ copied S B) :
    (pointIso x e).hom = atPoint x e.hom := rfl

/-- The reverse comparison of `pointIso` reads the given inverse in §10.1. -/
theorem pointIso_inv (x : S) (e : copied S A ≅ copied S B) :
    (pointIso x e).inv = atPoint x e.inv := rfl

/-- The Chapter 4 constant structure functor gives the identity law for `lift` in §10.1. -/
theorem lift_id (S : Scheme.{u}) (A : Models U) : lift S (𝟙 A) = 𝟙 (copied S A) := by
  rw [lift, CategoryTheory.Functor.map_id]
  exact (constantStructureFunctor (theory U).signature S).map_id (underlying A)

/-- Native transition equations of §10.1 are preserved by `lift` on every base. -/
theorem lift_comp (S : Scheme.{u}) (f : A ⟶ B) (g : B ⟶ C) :
    lift S (f ≫ g) = lift S f ≫ lift S g := by
  rw [lift, CategoryTheory.Functor.map_comp]
  exact (constantStructureFunctor (theory U).signature S).map_comp
    ((readFunctor U).map f).hom ((readFunctor U).map g).hom

/-- Copy a native identification of §10.1 over the entire splitting chart. -/
def liftIso (S : Scheme.{u}) (e : A ≅ B) : copied S A ≅ copied S B where
  hom := lift S e.hom
  inv := lift S e.inv
  hom_inv_id := by rw [← lift_comp, e.hom_inv_id, lift_id]
  inv_hom_id := by rw [← lift_comp, e.inv_hom_id, lift_id]

/-- Forward components of `liftIso` use the same copy map as ordinary §10.1 arrows. -/
theorem liftIso_hom (S : Scheme.{u}) (e : A ≅ B) : (liftIso S e).hom = lift S e.hom := rfl

/-- Inverse components of `liftIso` use the original native inverse from §10.1. -/
theorem liftIso_inv (S : Scheme.{u}) (e : A ≅ B) : (liftIso S e).inv = lift S e.inv := rfl

/-- Every point of a §10.1 splitting chart recovers the same copied native identification. -/
theorem pointIso_liftIso (x : S) (e : A ≅ B) : pointIso x (liftIso S e) = e :=
  Iso.ext (atPoint_lift x e.hom)

end SHIGURE.CopyRead
