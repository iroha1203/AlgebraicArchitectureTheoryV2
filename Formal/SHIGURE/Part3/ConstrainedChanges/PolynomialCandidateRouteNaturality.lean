import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePairRoute

/-! # Natural comparisons between coefficient routes

## Implementation notes

Work with arbitrary categories and the specified identifications.
This keeps the same computation available for all diagram indices.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]

/-- The arrow action of Theorem 8.6 through a specified reading
of the coefficient change, before passing to the marked groupoid. -/
def transportWhole (L : A ⥤ B) {F F' : D ⥤ A} {G G' : D ⥤ B}
    (i : F ⋙ L ≅ G) (i' : F' ⋙ L ≅ G') (m : F ≅ F') : G ≅ G' :=
  i.symm ≪≫ Functor.isoWhiskerRight m L ≪≫ i'

/-- Naturality in the whole comparison of Definition 8.5 for
the specified compositor of Theorem 8.6. -/
theorem pairRoute_natural
    (L : A ⥤ B) (M : B ⥤ C) (N : A ⥤ C) (c : L ⋙ M ≅ N)
    {F F' : D ⥤ A} {G G' : D ⥤ B} {H H' K K' : D ⥤ C}
    (i : F ⋙ L ≅ G) (j : G ⋙ M ≅ H) (k : F ⋙ N ≅ K)
    (i' : F' ⋙ L ≅ G') (j' : G' ⋙ M ≅ H') (k' : F' ⋙ N ≅ K') (m : F ≅ F') :
    transportWhole M j j' (transportWhole L i i' m) ≪≫ pairRoute L M N c F' G' H' K' i' j' k' =
      pairRoute L M N c F G H K i j k ≪≫ transportWhole N k k' m := by
  apply Iso.ext
  ext v
  have h := c.hom.naturality (m.hom.app v)
  simp only [Functor.comp_map] at h
  have t := congrArg M.map (i'.hom_inv_id_app v)
  simp only [Functor.map_comp, Functor.map_id] at t
  simp [transportWhole, pairRoute, reassoc_of% t, reassoc_of% h]

/-- The identity coefficient comparison of Theorem 8.6
commutes with every whole comparison of Definition 8.5. -/
theorem unitRoute_natural (L : A ⥤ A) (c : L ≅ 𝟭 A)
    {F F' G G' : D ⥤ A} (i : F ⋙ L ≅ G) (i' : F' ⋙ L ≅ G') (m : F ≅ F') :
    transportWhole L i i' m ≪≫ (i'.symm ≪≫ Functor.isoWhiskerLeft F' c) =
      (i.symm ≪≫ Functor.isoWhiskerLeft F c) ≪≫ m := by
  apply Iso.ext
  ext v
  simp [transportWhole]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
