import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathTower
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionNerveLaws

/-! # Composing two supported restrictions on complete primitive paths -/

noncomputable section

universe u v w
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges RawArrowPaths EvaluatedTransport

variable {A B C D E H : Type u}
  [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} H]
  {A' B' C' D' E' H' : Type w}
  (a : A' ≃ Arrow A) (b : B' ≃ Arrow B) (c : C' ≃ Arrow C)
  (d : D' ≃ Arrow D) (e : E' ≃ Arrow E) (h : H' ≃ Arrow H)
  {F : A ⥤ D} {G : B ⥤ E} {L : C ⥤ H}
  {P : A ⥤ B} {Q : B ⥤ C} {R : A ⥤ C}
  {P' : D ⥤ E} {Q' : E ⥤ H} {R' : D ⥤ H}
  {p : P ⋙ Q = R} {q : P' ⋙ Q' = R'}
  {x : P ⋙ G ≅ F ⋙ P'} {y : Q ⋙ L ≅ G ⋙ Q'} {z : R ⋙ L ≅ F ⋙ R'}

/-- Theorem 7.7. The original equation comparing direct and iterated
restrictions yields the full diagram of natural isomorphisms on paths. -/
theorem NerveRestrictComp.paths {n : ℕ} (law : NerveRestrictComp F G L P Q R P' Q' R' p q x y z n) :
    (Functor.isoWhiskerRight (pathTower a b c (eqToIso p) n) (RawArrowPaths.map c h L n) ≪≫
        (pathInterchange a c d h R L F R' z n).iso) =
      (Functor.associator _ _ _ ≪≫
        (Functor.isoWhiskerLeft (RawArrowPaths.map a b P n) (pathInterchange b c e h Q L G Q' y n).iso ≪≫
          ((Functor.associator _ _ _).symm ≪≫
            (Functor.isoWhiskerRight (pathInterchange a b d e P G F P' x n).iso
                (RawArrowPaths.map e h Q' n) ≪≫
              (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft
                (RawArrowPaths.map a d F n) (pathTower d e h (eqToIso q) n)))))) := by
  refine lift_interchange_upper_first
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence c n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence e n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence h n).functor)
    (map_evaluation a d F n) (map_evaluation b e G n) (map_evaluation c h L n)
    (map_evaluation a b P n) (map_evaluation b c Q n) (map_evaluation a c R n)
    (map_evaluation d e P' n) (map_evaluation e h Q' n) (map_evaluation d h R' n)
    (contextNerveTower (eqToIso p) n) (contextNerveTower (eqToIso q) n)
    (contextNerveSquare x n) (contextNerveSquare y n) (contextNerveSquare z n) ?_
  unfold NerveRestrictComp at law
  apply Iso.ext
  apply NatTrans.ext
  funext X
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Iso.symm_hom, Functor.comp_obj, Category.id_comp,
    Category.assoc, contextNerveTower, contextNerveSquare] using congrArg (fun t => t.hom.app X) law

end SHIGURE.PolynomialRealizations.FixedShared
