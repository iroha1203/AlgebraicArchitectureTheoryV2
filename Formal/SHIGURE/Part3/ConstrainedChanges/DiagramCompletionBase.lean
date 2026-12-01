import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # Completion groupoids with a specified identification on the fixed diagram

Definition 8.11 and Equation (8.2). Ordinary edges belong to the ambient
category. Taking the core of the functor category makes comparisons invertible.
-/

universe u v u₁ v₁ u₂ v₂

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type u} [CategoryTheory.Category.{v} J] {K : Type u₁} [CategoryTheory.Category.{v₁} K]
  {A : Type u₂} [CategoryTheory.Category.{v₂} A]

/-- Restriction on diagram groupoids. Ordinary edges of the diagram are
not required to be invertible. -/
def diagramRestriction (ι : K ⥤ J) : Core (J ⥤ A) ⥤ Core (K ⥤ A) :=
  ((whiskeringLeft K J A).obj ι).core

/-- Definition 8.11, including the complete fixed natural isomorphism. -/
abbrev DiagramCompletion (ι : K ⥤ J) (fixed : K ⥤ A) :=
  EndpointFiber (diagramRestriction ι) (Core.mk fixed)

/-- Constructor API for the independent semantic completion groupoid. -/
def diagramCompletionObj (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : J ⥤ A) (α : ι ⋙ D ≅ fixed) : DiagramCompletion ι fixed :=
  endpointFiberObj (diagramRestriction ι) ⟨fixed⟩ ⟨D⟩ (Core.isoMk α)

/-- Read the actual natural identification in a completion. -/
def fixedIdentification (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : DiagramCompletion ι fixed) : ι ⋙ D.fst.of ≅ fixed :=
  D.iso.hom.iso

/-- Equation (8.2): every comparison preserves the entire fixed diagram. -/
theorem diagramCompletion_comparison (ι : K ⥤ J) (fixed : K ⥤ A)
    {D D' : DiagramCompletion ι fixed} (β : D ⟶ D') :
    isoWhiskerLeft ι β.fst.iso ≪≫ fixedIdentification ι fixed D' =
      fixedIdentification ι fixed D := by
  apply Iso.ext
  exact congrArg (fun f => f.iso.hom)
    (endpointFiber_hom_condition (diagramRestriction ι) (Core.mk fixed) β)

/-- Definition 8.11's fixed-fiber description is literally the mathlib
two-fiber product, with no additional properties of its objects. -/
def diagramCompletionTwoFiberEquivalence (ι : K ⥤ J) (fixed : K ⥤ A) :
    DiagramCompletion ι fixed ≌
      CategoricalPullback (diagramRestriction ι)
        ((Functor.const (Discrete PUnit.{1})).obj (Core.mk fixed)) :=
  CategoryTheory.Equivalence.refl

end SHIGURE.ConstrainedChanges
