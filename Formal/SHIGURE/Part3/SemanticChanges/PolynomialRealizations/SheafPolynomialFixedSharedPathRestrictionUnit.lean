import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionNerveLaws

/-! # Identity restriction on complete primitive paths -/

noncomputable section

universe u v w
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges RawArrowPaths EvaluatedTransport

variable {A B : Type u} [Category.{v} A] [Category.{v} B]
  {S T : Type w} (a : S ≃ Arrow A) (b : T ≃ Arrow B)
  {F : A ⥤ B} {P : A ⥤ A} {Q : B ⥤ B}
  {p : P = 𝟭 A} {q : Q = 𝟭 B} {χ : P ⋙ F ≅ F ⋙ Q}

/-- Theorem 7.7. The comparison for the identity restriction lifts
through evaluation to the same unit diagram on whole primitive paths. -/
theorem NerveRestrictId.paths {n : ℕ} (law : NerveRestrictId F p q χ n) :
    Functor.isoWhiskerRight (pathUnit a (eqToIso p) n) (RawArrowPaths.map a b F n) ≪≫
        Functor.leftUnitor _ =
      (pathInterchange a a b b P F F Q χ n).iso ≪≫
        (Functor.isoWhiskerLeft (RawArrowPaths.map a b F n) (pathUnit b (eqToIso q) n) ≪≫
          Functor.rightUnitor _) := by
  refine lift_interchange_left_unit
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence a n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence b n).functor)
    (map_evaluation a b F n) (map_evaluation b b Q n) (map_evaluation a a P n)
    (contextNerveUnit (eqToIso q) n) (contextNerveUnit (eqToIso p) n)
    (contextNerveSquare χ n) ?_
  unfold NerveRestrictId at law
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
    Functor.leftUnitor_hom_app, Functor.id_obj, Functor.comp_obj, Category.comp_id,
    contextNerveUnit, contextNerveSquare] using congrArg (fun e => e.hom.app x) law

end SHIGURE.PolynomialRealizations.FixedShared
