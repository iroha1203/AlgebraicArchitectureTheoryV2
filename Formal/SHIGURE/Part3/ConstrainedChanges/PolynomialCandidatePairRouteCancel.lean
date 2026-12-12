import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePairRoute

/-! # Cancellation in the coefficient compositor

## Implementation notes

The map from direct to iterated change contains the two
identifications that the one-step comparisons remove.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ B) (M : B ⥤ C) (N : A ⥤ C) (c : L ⋙ M ≅ N)
    (F : D ⥤ A) (G : D ⥤ B) (H K : D ⥤ C)
    (i : F ⋙ L ≅ G) (j : G ⋙ M ≅ H) (k : F ⋙ N ≅ K)

/-- The image of the compositor in Theorem 8.6 reduces to
the given native compositor after the two one-step comparisons. -/
theorem pairRoute_cancel (e : H ≅ K) (he : e = pairRoute L M N c F G H K i j k) :
    k.inv ≫ Functor.whiskerLeft F c.inv =
      e.inv ≫ j.inv ≫ Functor.whiskerRight i.inv M := by
  subst e
  unfold pairRoute
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    Category.assoc, Iso.hom_inv_id_assoc]
  ext v
  have h := congrArg M.map (i.hom_inv_id_app v)
  simp only [Functor.map_comp, Functor.map_id] at h
  simp [h]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
