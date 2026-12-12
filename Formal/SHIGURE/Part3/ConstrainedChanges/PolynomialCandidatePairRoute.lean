import Mathlib.CategoryTheory.Whiskering

/-! # Transport of compositors along identified diagram functors

## Implementation notes

Compute the component before specializing any of the three
coefficient maps to the original model action.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ B) (M : B ⥤ C) (N : A ⥤ C) (c : L ⋙ M ≅ N)
    (F : D ⥤ A) (G : D ⥤ B) (H K : D ⥤ C)
    (i : F ⋙ L ≅ G) (j : G ⋙ M ≅ H) (k : F ⋙ N ≅ K)

/-- In Theorem 8.6 compare the iterated execution with the
direct one through the original coefficient compositor. -/
def pairRoute : H ≅ K :=
  j.symm ≪≫ Functor.isoWhiskerRight i.symm M ≪≫ Functor.isoWhiskerLeft F c ≪≫ k

/-- The single-object comparison of Theorem 8.6 before
passing to whole executions. The intermediate objects and
identifications are the given coefficient transports. -/
def pairAt (a : A) (b : B) (s t : C)
    (i : L.obj a ≅ b) (j : M.obj b ≅ s) (k : N.obj a ≅ t) : s ⟶ t :=
  j.inv ≫ M.map i.inv ≫ c.hom.app a ≫ k.hom

/-- Each vertex comparison in Theorem 8.6 is exactly the
identified composite from the two original restrictions. -/
theorem pairRoute_hom (v : D) :
    (pairRoute L M N c F G H K i j k).hom.app v =
      pairAt L M N c (F.obj v) (G.obj v) (H.obj v) (K.obj v) (i.app v) (j.app v) (k.app v) := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
