import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientTestEquiv
import Mathlib.CategoryTheory.Elements

/-! # The coefficient base for the fixed declarations of Definition 8.5

## Implementation notes

Theorem 8.6 allows arbitrary coefficient maps. At each translation index
the prescribed sections pull back along the map of schemes. Keeping these
sections in the base gives successive maps a common intermediate fiber.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory Opposite
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}

/-- The prescribed coordinates of Definition 8.5 at all translation indices.
Theorem 8.6 pulls back their values by the map on global sections, whose
identity and composition laws hold definitionally on each entry. -/
def coefficientDeclarations (P : I → PolynomialDiagramSpec k) :
    (Over (Spec (.of k)))ᵒᵖ ⥤ Type u where
  obj T := ∀ i, OriginalExtraCoordinates (P i) T.unop
  map f d i := OriginalExtraCoordinates.pullback f.unop (d i)
  map_id _ := by
    funext d i
    rfl
  map_comp _ _ := by
    funext d i
    rfl

/-- A base of Theorem 8.6 carries the declarations of Definition 8.5.
An arrow identifies the target declarations with the pulled sections. -/
abbrev CoefficientBase (P : I → PolynomialDiagramSpec k) :=
  (coefficientDeclarations P).Elements

/-- Every coefficient map in Theorem 8.6 gives an arrow with the prescribed
target of Definition 8.5, with no flatness or choice of basis required. -/
def coefficientBaseArrow {P : I → PolynomialDiagramSpec k} {T U : Over (Spec (.of k))}
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T) :
    (coefficientDeclarations P).elementsMk (op T) decl ⟶
      (coefficientDeclarations P).elementsMk (op U) (fun i => OriginalExtraCoordinates.pullback f (decl i)) :=
  ⟨f.op, rfl⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
