import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathUnitLaw
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextNerveLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathInterchange

/-! # The unit law for complete paths under a change of presentation -/

noncomputable section

universe u v w
namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges RawArrowPaths EvaluatedTransport

variable {A B : Type u} [Category.{v} A] [Category.{v} B]
  {P Q : Type w} (a : P ≃ Arrow A) (b : Q ≃ Arrow B)
  {L : A ⥤ B} {F : A ⥤ A} {G : B ⥤ B}
  {k : L ⋙ G ≅ F ⋙ L} {X : F ≅ 𝟭 A} {Y : G ≅ 𝟭 B}

/-- Theorem 7.7. Apply the original unit comparison on all paths. -/
def pathUnit (X : F ≅ 𝟭 A) (n : ℕ) : RawArrowPaths.map a a F n ≅ 𝟭 _ :=
  lift (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence a n).functor)
    (map_evaluation a a F n) (unit _) (contextNerveUnit X n)

/-- Theorem 7.7. The actual path interchange preserves the original unit
after restriction, in arbitrary degree and for arbitrary edge records. -/
theorem ContextUnitLaw.paths (law : ContextUnitLaw L k X Y) (n : ℕ) :
    ContextUnitLaw (RawArrowPaths.map a b L n)
      (pathInterchange a b a b L G F L k n).iso (pathUnit a X n) (pathUnit b Y n) :=
  ContextUnitLaw.reflect
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence a n).functor)
    (Functor.FullyFaithful.ofFullyFaithful (pathEquivalence b n).functor)
    (map_evaluation a b L n) (map_evaluation b b G n) (map_evaluation a a F n)
    (law.nerve n)

end SHIGURE.PolynomialRealizations.FixedShared
