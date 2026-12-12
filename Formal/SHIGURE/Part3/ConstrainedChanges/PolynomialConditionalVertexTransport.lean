import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily

/-! # Reading transported comparisons at a vertex

## Implementation notes

Use a vertex of the original path quotient. Evaluation on the
core of the functor category commutes with postcomposition.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

/-- Construction 8.8. Evaluate a comparison of indexed executions
at the selected endpoint, preserving its action on all arrows. -/
def vertexTransport {I D A B C E : Type*} [Category* I] [Category* D]
    [Category* A] [Category* B] [Category* C] [Category* E]
    (v : D) (F : A ⥤ B) (L : C ⥤ E) (P : A ⥤ I × Core (D ⥤ C))
    (Q : B ⥤ I × Core (D ⥤ E))
    (e : F ⋙ Q ≅ P ⋙ (𝟭 I).prod (diagramMeaningTransport D L)) :
    F ⋙ Q ⋙ CategoryTheory.Prod.snd I (Core (D ⥤ E)) ⋙ ((evaluation D E).obj v).core ≅
      (P ⋙ CategoryTheory.Prod.snd I (Core (D ⥤ C)) ⋙ ((evaluation D C).obj v).core) ⋙ L.core :=
  Functor.isoWhiskerRight e
    (CategoryTheory.Prod.snd I (Core (D ⥤ E)) ⋙ ((evaluation D E).obj v).core)

/-- Construction 8.8. Restrict the endpoint comparison to the
specified admitted records, keeping the original components. -/
def restrictVertexTransport {A B C E : Type*} [Category* A] [Category* B] [Category* C] [Category* E]
    (P : ObjectProperty A) (Q : ObjectProperty B) (F : A ⥤ B)
    (h : ∀ X : P.FullSubcategory, Q (F.obj X.obj))
    (R : A ⥤ C) (S : B ⥤ E) (L : C ⥤ E) (e : F ⋙ S ≅ R ⋙ L) :
    Q.lift (P.ι ⋙ F) h ⋙ (Q.ι ⋙ S) ≅ (P.ι ⋙ R) ⋙ L :=
  Functor.isoWhiskerLeft P.ι e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
