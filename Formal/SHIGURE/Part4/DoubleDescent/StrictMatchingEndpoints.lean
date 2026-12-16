import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingData

/-! # Gluing arrows between local families in Proposition 10.10

Both endpoints come from the matching category. Projecting the strict
functor identity of Chapter 3 to one piece compares the actual arrows
even before the restricted endpoints have been identified.
-/

namespace SHIGURE.StrictMatching
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U) {A B : OrdinaryMatch K.piece} (f : A ⟶ B)

/-- Restriction API for `ordinaryGlue` in Proposition 10.10. The matching arrow
already records strict agreement on overlaps, so no global endpoints are needed. -/
theorem glue_piece_heq (i : K.Index) :
    (Selected.modelRestriction (K.subset i)).map (K.ordinaryGlue.map f) ≍
      (show OrdinaryMatch.Hom A B from f).pieceMap i := by
  have projected : K.ordinaryGlue ⋙ Selected.modelRestriction (K.subset i) =
      OrdinaryMatch.project (piece := K.piece) i := by
    rw [← K.ordinaryRead_project i, ← Functor.assoc, K.ordinaryGlue_comp_read, Functor.id_comp]
  exact (Functor.hcongr_hom projected f).trans (OrdinaryMatch.project_map i f)

/-- Uniqueness API for `ordinaryGlue` in Proposition 10.10. Once both families
are glued, the prescribed components determine a map by Chapter 3 descent. -/
theorem unique_glue_map (g : K.ordinaryGlue.obj A ⟶ K.ordinaryGlue.obj B)
    (h : ∀ i, (Selected.modelRestriction (K.subset i)).map g ≍
      (show OrdinaryMatch.Hom A B from f).pieceMap i) :
    g = K.ordinaryGlue.map f := by
  apply (K.existsUnique_ordinary_assemble_heq (A := K.ordinaryGlue.obj A)
    (B := K.ordinaryGlue.obj B) (K.ordinaryRead.map (K.ordinaryGlue.map f))).unique
  · intro i
    exact ((h i).trans (glue_piece_heq K f i).symm).trans
      (K.ordinaryRead_map_heq (K.ordinaryGlue.map f) i).symm
  · exact fun i => (K.ordinaryRead_map_heq (K.ordinaryGlue.map f) i).symm

end SHIGURE.StrictMatching
