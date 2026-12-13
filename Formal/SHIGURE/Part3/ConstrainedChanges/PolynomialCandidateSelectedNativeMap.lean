import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedContexts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedCrossChange
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeChangeExists

/-! # Retained columns of a comparison between independent diagrams

## Implementation notes

Pass to the original chosen representative once. This handles all
native maps before inverses or any equations on paths or marks.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open RealizationFamilies PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (V : (v : Q.shape.Vertex) → DeclarationContext (diagramPresentation Q v))
    {T : Over (Spec (.of k))} (D : IndependentMarkedDiagram P T) (E : IndependentMarkedDiagram Q T)
    {a : P.shape.Vertex} {b : Q.shape.Vertex}
    (I : Interpretation (P.theory a) (Q.theory b))
    (h : RepresentativeSupported (crossDiagramInterpretation I) (U a) (V b))

/-- Vertex construction for Theorem 8.6. The bounded sheaf reduct gives an object over the selected
equation theory before aligning the diagram shapes. -/
def selectedNativeVertex (v : P.shape.Vertex) :
    TotalCategory (sheafPolynomialDiagramSemantics T.left) :=
  ⟨contextSelectedPolynomialTheory (U v),
    LocallyFreePolynomialModels.ofBounded (selectedSheafVertex P U (D.model v))⟩

/-- Column inclusion for Theorem 8.6. The selected vertex uses the same carrier sheaf, so dropping
the sort membership proof suffices to compare native maps. -/
def selectedNativeColumn (v : P.shape.Vertex) (M : T.left.Modules) :
    Points M (selectedNativeVertex U D v) → Points M (D.originalVertex v)
  | ⟨s, x⟩ => ⟨s.val, x⟩

/-- Theorem 8.6, step 5. A native comparison over the class of a
supported representative has a restricted map realizing exactly the
original action on retained columns. Definition 8.5 permits distinct
translation indices at the endpoints. -/
theorem selectedNativeMap_exists (f : D.originalVertex a ⟶ E.originalVertex b)
    (base : f.base = ObjectProperty.homMk (Theory.ofInterpretation I)) :
    ∃ g : selectedNativeVertex U D a ⟶ selectedNativeVertex V E b,
      g.base = ObjectProperty.homMk (Theory.ofInterpretation
        (crossSelectedEquationInterpretation (U a) (V b) h.restrictedInterpretation)) ∧
      ∀ (M : T.left.Modules) (p : Points M (selectedNativeVertex U D a)),
        selectedNativeColumn V E b M (PolynomialCandidateNativePins.map M g p) =
          PolynomialCandidateNativePins.map M f (selectedNativeColumn U D a M p) := by
  obtain ⟨H, rfl⟩ := nativeChange_exists (S := polynomialCandidateVertexTheory P a)
    (T := polynomialCandidateVertexTheory Q b) I (D.model a) (E.model b) f base
  let J := crossSelectedEquationInterpretation (U a) (V b) h.restrictedInterpretation
  let G := selectedCrossChange U V I h H
  refine ⟨boundedSheafPolynomialPrimitiveEdge (S := contextSelectedPolynomialTheory (U a))
    (T := contextSelectedPolynomialTheory (V b)) J (selectedSheafVertex P U (D.model a))
      (selectedSheafVertex Q V (E.model b)) G, rfl, ?_⟩
  rintro M ⟨s, x⟩
  rw [nativeChange_column]
  exact (nativeChange_column (S := polynomialCandidateVertexTheory P a)
    (T := polynomialCandidateVertexTheory Q b) I (D.model a) (E.model b) H M s.val x).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
