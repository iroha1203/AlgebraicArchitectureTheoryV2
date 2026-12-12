import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCorePairCancel

/-! # The two projections of an identified diagram compositor

## Implementation notes

Retain the translation as well as the whole comparison on the
path quotient when cancelling the two reading identifications.
-/

universe w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {A B C : Type (w+1)} {D : Type w} [Category.{w} A] [Category.{w} B] [Category.{w} C] [Category.{w} D]
    (L : A ⥤ B) (M : B ⥤ C) (N : A ⥤ C) (c : L ⋙ M ≅ N)
    (F : D ⥤ A) (G : D ⥤ B) (H K : D ⥤ C)
    (i : F ⋙ L ≅ G) (j : G ⋙ M ≅ H) (k : F ⋙ N ≅ K)

/-- The aggregate equality of Theorem 8.6 holds at any fixed
translation index, with both projections visible in the product. -/
theorem indexedCorePair_cancel {I : Type w} [Groupoid.{w} I] (a : I) (u : a ⟶ a) (hu : u = 𝟙 a)
    (e : H ≅ K) (he : e = pairRoute L M N c F G H K i j k) :
    (show (a, Core.mk K) ⟶ (a, Core.mk (F ⋙ N)) from (𝟙 a, CoreHom.mk k.symm)) ≫
      (show (a, Core.mk (F ⋙ N)) ⟶ (a, Core.mk ((F ⋙ L) ⋙ M)) from
        (𝟙 a, CoreHom.mk (Functor.isoWhiskerLeft F c.symm))) =
    (show (a, Core.mk K) ⟶ (a, Core.mk H) from (Groupoid.inv u, CoreHom.mk e.symm)) ≫
      (show (a, Core.mk H) ⟶ (a, Core.mk (G ⋙ M)) from (𝟙 a, CoreHom.mk j.symm)) ≫
      ((𝟭 I).prod (diagramMeaningTransport D M)).map
        (show (a, Core.mk G) ⟶ (a, Core.mk (F ⋙ L)) from (𝟙 a, CoreHom.mk i.symm)) := by
  apply Prod.ext
  · change 𝟙 a ≫ 𝟙 a = Groupoid.inv u ≫ 𝟙 a ≫ 𝟙 a
    simp [hu]
  · exact corePair_cancel L M N c F G H K i j k e he

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
