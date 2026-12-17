import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingWords
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionExtend

/-! # Actual actions and a comparison on generators in Theorem 12.6

## Implementation notes

We keep the two state presheaves separate. The equation orbit map at
each lift is bijective, a formulation of free transitivity that does not
supply any lift. Local choices and the completeness tests are separate.
 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

universe a b
variable {P : Presentation.{u,v,w} C} {E : Equations.{u,v,w,t,r,s} C}

/-- Action data from hypotheses 1–3, including the original generator comparison. -/
structure Actions (L : Reading P E) where
  /-- Actual semantic states. -/
  X : Cᵒᵖ ⥤ Type a
  /-- Independent equation lifts. -/
  Y : Cᵒᵖ ⥤ Type b
  /-- The actual comparison of states. -/
  β : ∀ A, X.obj A → Y.obj A
  /-- Naturality written pointwise to allow different universes of states. -/
  natural : ∀ {A B} (f : A ⟶ B) (x : X.obj A), Y.map f (β A x) = β B (X.map f x)
  /-- The action before taking the quotient. -/
  words : ∀ A, AddAction (P.Word A) (X.obj A)
  /-- The generated coefficient ring acts by addition on equation lifts. -/
  shifts : ∀ A, AddAction (E.Ring A) (Y.obj A)
  /-- A repair word acts compatibly with restriction. -/
  word_map : letI := words
    ∀ {A B} (f : A ⟶ B) (g : P.Word A) (x : X.obj A),
      X.map f (g +ᵥ x) = FreeAbelianGroup.map (P.S.map f) g +ᵥ X.map f x
  /-- Equation translations commute with restriction. -/
  shift_map : letI := shifts
    ∀ {A B} (f : A ⟶ B) (q : E.Ring A) (y : Y.obj A),
      Y.map f (q +ᵥ y) = E.cut f q +ᵥ Y.map f y
  /-- Word relations act as the identity. -/
  trivial : letI := words
    ∀ A (g : P.Word A), g ∈ P.rel A → ∀ x : X.obj A, g +ᵥ x = x
  /-- Any two semantic states are connected by an actual word. -/
  move : letI := words
    ∀ A (x x' : X.obj A), ∃ g : P.Word A, g +ᵥ x = x'
  /-- Each occupied equation fiber is a torsor. -/
  orbit : letI := shifts
    ∀ A (y : Y.obj A), Function.Bijective fun q : E.Ring A => q +ᵥ y
  /-- Only one supported atom at a time enters the compatibility input. -/
  generator : letI := words
    letI := shifts
    ∀ A (d : P.S.obj A) (x : X.obj A),
      β A (FreeAbelianGroup.of d +ᵥ x) = L.chi A d +ᵥ β A x

end SHIGURE.Saga
