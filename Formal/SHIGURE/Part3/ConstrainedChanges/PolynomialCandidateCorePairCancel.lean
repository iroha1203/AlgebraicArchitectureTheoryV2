import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePairRouteCancel

/-! # The coefficient compositor inside the diagram core

## Implementation notes

Read the composite in the diagram core before specializing to
any of the original changes of coefficients.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ B) (M : B ⥤ C) (N : A ⥤ C) (c : L ⋙ M ≅ N)
    (F : D ⥤ A) (G : D ⥤ B) (H K : D ⥤ C)
    (i : F ⋙ L ≅ G) (j : G ⋙ M ≅ H) (k : F ⋙ N ≅ K)

/-- In Theorem 8.6 the same whole equality holds for the actual
postcomposition map in the core of the quotient diagram category. -/
theorem corePair_cancel (e : H ≅ K) (he : e = pairRoute L M N c F G H K i j k) :
    CoreHom.mk k.symm ≫ CoreHom.mk (Functor.isoWhiskerLeft F c.symm) =
      CoreHom.mk e.symm ≫ CoreHom.mk j.symm ≫ (diagramMeaningTransport D M).map (CoreHom.mk i.symm) := by
  apply Core.hom_ext
  exact pairRoute_cancel L M N c F G H K i j k e he

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
