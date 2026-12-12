import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathInterchange
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionNerveExamples

/-! # A genuine change of comparison is detected at the first vertex

For Theorem 7.7 use the original two-sort model with full relation and
partial domain. Both routes are identical. The simultaneous flip changes
the prescribed comparison without changing any of the four functors.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.RestrictionNerveExamples

open CategoryTheory PolynomialRealizations.FixedShared RawArrowPaths EvaluatedTransport

local notation "a" => Equiv.refl (Arrow C)
variable (n : ℕ)

/-- Extract the constraint at an evaluated vertex when both paths of
functors agree and the proposed comparison is the identity. -/
private theorem forced {X Y A B : Type*} [Category* X] [Category* Y] [Category* A] [Category* B]
    {E : X ⥤ A} {D : Y ⥤ B} {L : X ⥤ Y} {F : A ⥤ B}
    (p : L ⋙ D ≅ E ⋙ F) (t : F ≅ F)
    (w : Functor.isoWhiskerRight (Iso.refl L) D ≪≫ p =
      p ≪≫ Functor.isoWhiskerLeft E t) (x : X) :
    𝟙 _ = t.hom.app (E.obj x) := by
  have atX := congrArg (fun k => k.hom.app x) w
  change D.map (𝟙 (L.obj x)) ≫ p.hom.app x = p.hom.app x ≫ t.hom.app (E.obj x) at atX
  rw [D.map_id, Category.id_comp] at atX
  exact (cancel_epi (p.hom.app x)).mp ((Category.comp_id _).trans atX)

/-- Theorem 7.7. An identity candidate cannot lift the Part I swap on
both sorts, even though both routes of the path square are identical. -/
theorem rejectsWrongInterchange :
    ¬ ∃ e : PathInterchange a a a a (𝟭 C) selectFull (𝟭 C) selectFull flipBoth n,
      e.iso = Iso.refl _ := by
  rintro ⟨e, same⟩
  let X := (pathEquivalence a n).inverse.obj (constantChain n)
  have pasted := e.paste_eq
  rw [same] at pasted
  have bad := forced
    (paste (map_evaluation a a (𝟭 C) n) (map_evaluation a a selectFull n))
    (changeNerveMapIso flipBoth n) pasted X
  have image := congrArg (fun h => ((h.iso.app (0 : Fin (n + 1))).hom.hom.onSort false false)) bad
  exact Bool.false_ne_true image

end SHIGURE.SemanticChanges.RestrictionNerveExamples
