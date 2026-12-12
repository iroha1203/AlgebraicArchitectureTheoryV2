import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathTowerLaw
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextNerveLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathInterchange

/-! # Composition of coefficient transport on the original primitive paths -/

noncomputable section

universe u v w
namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges RawArrowPaths EvaluatedTransport

variable {A B C D E H : Type u}
  [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D]
  [Category.{v} E] [Category.{v} H]
  {A' B' C' D' E' H' : Type w}
  (a : A' ≃ Arrow A) (b : B' ≃ Arrow B) (c : C' ≃ Arrow C)
  (d : D' ≃ Arrow D) (e : E' ≃ Arrow E) (h : H' ≃ Arrow H)
  {P : A ⥤ B} {Q : C ⥤ D} {R : E ⥤ H}
  {F : A ⥤ C} {G : C ⥤ E} {K : A ⥤ E}
  {F' : B ⥤ D} {G' : D ⥤ H} {K' : B ⥤ H}
  {i : P ⋙ F' ≅ F ⋙ Q} {j : Q ⋙ G' ≅ G ⋙ R} {k : P ⋙ K' ≅ K ⋙ R}
  {x : F ⋙ G ≅ K} {y : F' ⋙ G' ≅ K'}

/-- Theorem 7.7. Compare two consecutive coefficient transports and
their direct composite on paths with independent edge records. -/
def pathTower (x : F ⋙ G ≅ K) (n : ℕ) :
    RawArrowPaths.map a c F n ⋙ RawArrowPaths.map c e G n ≅ RawArrowPaths.map a e K n :=
  lift (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence e n).functor)
    (paste (map_evaluation a c F n) (map_evaluation c e G n))
    (map_evaluation a e K n) (contextNerveTower x n)

/-- Theorem 7.7. The three actual path comparisons commute with the
two lifted coefficient compositors on the entire path categories. -/
theorem ContextTowerLaw.paths (law : ContextTowerLaw P Q R i j k x y) (n : ℕ) :
    ContextTowerLaw (RawArrowPaths.map a b P n) (RawArrowPaths.map c d Q n)
      (RawArrowPaths.map e h R n) (pathInterchange a b c d P F' F Q i n).iso
      (pathInterchange c d e h Q G' G R j n).iso (pathInterchange a b e h P K' K R k n).iso
      (pathTower a c e x n) (pathTower b d h y n) :=
  ContextTowerLaw.reflect
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence e n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence d n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence h n).functor)
    (map_evaluation a b P n) (map_evaluation c d Q n) (map_evaluation e h R n)
    (map_evaluation a c F n) (map_evaluation c e G n) (map_evaluation a e K n)
    (map_evaluation b d F' n) (map_evaluation d h G' n) (map_evaluation b h K' n)
    (law.nerve n)

end SHIGURE.PolynomialRealizations.FixedShared
