import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingDetection
import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingEndpoints

/-! # Fixed arrows over the strict union of the two endpoints in Proposition 10.10

## Implementation notes

The arrow tests are dependent on their two models. Transport by
literal equality of both endpoints before using equality of the maps.
This does not permit a change by conjugacy along automorphisms.
-/

noncomputable section
namespace SHIGURE.StrictMatching
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (T : Tests P) (K : DeclarationCover U)

/-- Strict equality of both interpretations and the component is sufficient to
transfer a fixed condition even if the condition is sensitive to actual names. -/
theorem transfer {X Y X' Y' : Native U} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : X = X') (d : Y = Y') (h : f ≍ g) (k : fixedMap T g) : fixedMap T f := by
  cases e
  cases d
  cases eq_of_heq h
  exact k

variable {A B : OrdinaryMatch K.piece} (f : A ⟶ B)

/-- The original arrow conditions hold for the assembled map over the two
assembled ordinary endpoints. -/
theorem fixed_union (h : ∀ i, fixedMap T ((show OrdinaryMatch.Hom A B from f).pieceMap i)) :
    fixedMap T (K.ordinaryGlue.map f) := by
  apply (fixedMap_iff T K _).mpr
  intro i
  exact transfer T (glue_piece K A i) (glue_piece K B i) (glue_piece_heq K f i) (h i)

/-- Proposition 10.10 on ordinary models. All three fixed conditions are retained,
and the global arrow between the uniquely assembled objects is itself unique. -/
theorem strict_union (ha : ∀ i, fixed T (A.pieceModel i)) (hb : ∀ i, fixed T (B.pieceModel i))
    (h : ∀ i, fixedMap T ((show OrdinaryMatch.Hom A B from f).pieceMap i)) :
    fixed T (K.ordinaryGlue.obj A) ∧ fixed T (K.ordinaryGlue.obj B) ∧
      ∃! g : K.ordinaryGlue.obj A ⟶ K.ordinaryGlue.obj B, fixedMap T g ∧
        ∀ i, (Selected.modelRestriction (K.subset i)).map g ≍
          (show OrdinaryMatch.Hom A B from f).pieceMap i := by
  refine ⟨(fixed_iff T K _).mpr ?_, (fixed_iff T K _).mpr ?_, K.ordinaryGlue.map f,
    ⟨fixed_union T K f h, glue_piece_heq K f⟩, fun g hg => unique_glue_map K f g hg.2⟩
  · intro i
    rw [glue_piece]
    exact ha i
  · intro i
    rw [glue_piece]
    exact hb i

end SHIGURE.StrictMatching
