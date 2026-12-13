import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraTests

/-! # Independent marked diagrams before imposing the arithmetic equations

## Implementation notes

The data of Definition 8.5 live over the original base scheme. The new
equations affect the admissibility test only. Keeping both directions
on the original data makes this independence explicit without choosing
an atlas or requiring a presentation of the diagram.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  {T : Over (Spec (.of k))}

/-- Include the original diagram with its actual identifications and sections. -/
def mark (A : IndependentMarkedDiagram P T) : IndependentMarkedDiagram L.compile T :=
  ⟨A.model, A.edge, A.fixedMark, A.sharedFrame, A.sharedComm, A.parameter⟩

/-- Recover the entire marked diagram before testing the extra conditions. -/
def unmark (A : IndependentMarkedDiagram L.compile T) : IndependentMarkedDiagram P T :=
  ⟨A.model, A.edge, A.fixedMark, A.sharedFrame, A.sharedComm, A.parameter⟩

/-- The whole record is preserved, including the shared frames. -/
def marked : IndependentMarkedDiagram P T ≃ IndependentMarkedDiagram L.compile T where
  toFun := L.mark
  invFun := L.unmark
  left_inv _ := rfl
  right_inv _ := rfl

/-- The specified scalars for the original labels are unchanged. -/
def labels (decl : OriginalExtraCoordinates P T) : OriginalExtraCoordinates L.compile T :=
  ⟨decl.labels, decl.value⟩

variable (A : IndependentMarkedDiagram P T) {q : Spec (.of R) ⟶ T.left}

/-- Keep all actual frames over a given affine test, in both directions. -/
def frames : A.OriginalAffineTest q ≃ (L.mark A).OriginalAffineTest q where
  toFun a := ⟨a.frame, a.shared⟩
  invFun a := ⟨a.frame, a.shared⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
