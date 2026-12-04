import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveBase

/-! # The degree-zero and degree-one change nerve

The low-degree identifications of Theorem 7.7 are equivalences of categories,
including every comparison, before taking their cores. All semantic arrows
are objects in degree one. The only assumption is the category of Setting 7.1.

## Implementation notes

We use mathlib's `ComposableArrows` constructors and natural transformations
rather than transporting a category structure along its object-level
`arrowEquiv`. This makes the action on arbitrary commuting squares, the unit,
and the counit available before restricting to invertible comparisons.
-/

universe u v

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- The degree-zero identification evaluates the unique vertex, on all maps. -/
@[simps]
def composableArrowsZeroFunctor : ComposableArrows C 0 ⥤ C where
  obj X := X.obj 0
  map f := f.app 0

/-- Its inverse regards an object and any morphism as constant zero-chains. -/
@[simps]
def composableArrowsZeroInverse : C ⥤ ComposableArrows C 0 where
  obj X := ComposableArrows.mk₀ X
  map f := ComposableArrows.homMk₀ f
  map_id _ := by apply ComposableArrows.hom_ext₀; rfl
  map_comp _ _ := by apply ComposableArrows.hom_ext₀; rfl

/-- Theorem 7.7 in degree zero, before taking the core; the comparison is
constructed on all objects and all natural transformations. -/
def composableArrowsZeroEquivalence : ComposableArrows C 0 ≌ C where
  functor := composableArrowsZeroFunctor C
  inverse := composableArrowsZeroInverse C
  unitIso := NatIso.ofComponents
    (fun X => ComposableArrows.isoMk₀ (Iso.refl (X.obj 0))) (by
      intro X Y f
      apply ComposableArrows.hom_ext₀
      simp)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    simp)
  functor_unitIso_comp X := by simp [composableArrowsZeroFunctor]

/-- The degree-one identification sends every natural transformation to its
commuting square, with no invertibility requirement on either edge. -/
@[simps]
def composableArrowsOneFunctor : ComposableArrows C 1 ⥤ Arrow C where
  obj X := Arrow.mk X.hom
  map f := Arrow.homMk (f.app 0) (f.app 1) (f.naturality _).symm
  map_id _ := by apply Arrow.hom_ext <;> rfl
  map_comp _ _ := by apply Arrow.hom_ext <;> rfl

/-- Its inverse realizes every arrow and commuting square as a one-chain
and natural transformation. -/
@[simps]
def composableArrowsOneInverse : Arrow C ⥤ ComposableArrows C 1 where
  obj X := ComposableArrows.mk₁ X.hom
  map f := ComposableArrows.homMk₁ f.left f.right f.w.symm
  map_id _ := by apply ComposableArrows.hom_ext₁ <;> rfl
  map_comp _ _ := by apply ComposableArrows.hom_ext₁ <;> rfl

/-- Theorem 7.7 in degree one as an actual category equivalence, extending
the object-level `ComposableArrows.arrowEquiv` to every commuting square. -/
def composableArrowsOneEquivalence : ComposableArrows C 1 ≌ Arrow C where
  functor := composableArrowsOneFunctor C
  inverse := composableArrowsOneInverse C
  unitIso := NatIso.ofComponents
    (fun X => ComposableArrows.isoMk₁ (Iso.refl (X.obj 0))
      (Iso.refl (X.obj 1)) (by simp)) (by
        intro X Y f
        apply ComposableArrows.hom_ext₁ <;> simp)
  counitIso := NatIso.ofComponents
    (fun X => Arrow.isoMk (Iso.refl X.left) (Iso.refl X.right) (by simp)) (by
      intro X Y f
      apply Arrow.hom_ext <;> simp)
  functor_unitIso_comp X := by
    apply Arrow.hom_ext <;> simp [composableArrowsOneFunctor] <;> rfl

/-- Theorem 7.7: all zero-chains and their invertible comparisons are
exactly the model groupoid, via the constructed category equivalence. -/
def changeNerveZeroEquivalence : ChangeNerveGroupoid C 0 ≌ ModelGroupoid C :=
  (composableArrowsZeroEquivalence C).core

/-- Theorem 7.7: all one-chains and their invertible natural comparisons
are exactly all changes and their invertible commuting squares. -/
def changeNerveOneEquivalence : ChangeNerveGroupoid C 1 ≌ ChangeGroupoid C :=
  (composableArrowsOneEquivalence C).core

/-- The degree-zero comparison functor is precisely vertex evaluation. -/
theorem changeNerveZeroEquivalence_functor :
    (changeNerveZeroEquivalence C).functor = changeNerveVertex C 0 0 := rfl

/-- The degree-one comparison retains exactly the source endpoint functor. -/
theorem changeNerveOneEquivalence_source :
    (changeNerveOneEquivalence C).functor ⋙ source C = changeNerveSource C 1 := rfl

/-- The degree-one comparison retains exactly the target endpoint functor. -/
theorem changeNerveOneEquivalence_target :
    (changeNerveOneEquivalence C).functor ⋙ target C = changeNerveTarget C 1 := rfl

variable {C}

/-- On objects the category equivalence extends mathlib's full arrow bijection. -/
@[simp] theorem composableArrowsOneEquivalence_obj (X : ComposableArrows C 1) :
    (composableArrowsOneEquivalence C).functor.obj X =
      ComposableArrows.arrowEquiv X := rfl

/-- The original semantic map is read unchanged from the degree-one comparison. -/
@[simp] theorem changeNerveOneEquivalence_hom (X : ChangeNerveGroupoid C 1) :
    ((changeNerveOneEquivalence C).functor.obj X).of.hom =
      changeNerveEdge X 0 1 (by decide) := rfl

/-- Every source comparison is the zeroth component of the original comparison. -/
@[simp] theorem changeNerveOneEquivalence_map_left
    {X Y : ChangeNerveGroupoid C 1} (f : X ⟶ Y) :
    ((changeNerveOneEquivalence C).functor.map f).iso.hom.left =
      (f.iso.app 0).hom := rfl

/-- Every target comparison is the first component of the original comparison. -/
@[simp] theorem changeNerveOneEquivalence_map_right
    {X Y : ChangeNerveGroupoid C 1} (f : X ⟶ Y) :
    ((changeNerveOneEquivalence C).functor.map f).iso.hom.right =
      (f.iso.app 1).hom := rfl

/-- Every semantic map supplies a degree-one object, with no `IsIso` premise;
this constructor therefore includes all noninvertible changes. -/
@[simp] theorem changeNerveOneEquivalence_inverse_change {A B : C} (h : A ⟶ B) :
    (changeNerveOneEquivalence C).inverse.obj (change C h) =
      ⟨ComposableArrows.mk₁ h⟩ := rfl

/-- Realizing an arbitrary semantic map in degree one recovers that actual map. -/
@[simp] theorem changeNerveOneEquivalence_inverse_edge {A B : C} (h : A ⟶ B) :
    changeNerveEdge ((changeNerveOneEquivalence C).inverse.obj (change C h))
      0 1 (by decide) = h := rfl

end SHIGURE.SemanticChanges
