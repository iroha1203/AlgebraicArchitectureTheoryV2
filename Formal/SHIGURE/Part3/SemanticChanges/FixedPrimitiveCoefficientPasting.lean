import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaPasting
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Coefficient coherence at each fixed translation, Theorem 7.6

## Implementation notes

The coefficient family already carries the comparison between model changes
and theory pullbacks. Using its interchange equations keeps the prescribed
unit and composition on every state.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.CoefficientTheoryFamily
open CategoryTheory FixedPrimitiveChange EvaluatedTransport

variable {B J : Type*} [Category* B] [Category* J]
  (F : CoefficientTheoryFamily B J) {P Q : J} (u : P ⟶ Q)
  {R S T : B}

/-- Theorem 7.6. At fixed u the action on all native squares uses
the very same χ as Setting 7.1. -/
def fixedChange (b : R ⟶ S) :=
  nativeTransport (F.coefficientChange b P) (F.coefficientChange b Q) (F.interchange b u)

/-- Theorem 7.6. The unit modification in Setting 7.1 already satisfies
the required square on every target model. -/
def fixedChangeUnit (R : B) : F.fixedChange u (𝟙 R) ≅ 𝟭 _ :=
  nativeTransportComparison (F.interchange (𝟙 R) u)
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)
    (F.coefficientUnit R P) (F.coefficientUnit R Q) (by
      intro A
      simpa using F.interchange_coefficientUnit R u A) ≪≫ nativeTransportUnit _

/-- Theorem 7.6. The composition modification for the same coefficient
family yields the prescribed two-stage comparison on arbitrary states. -/
def fixedChangeComposition (b : R ⟶ S) (c : S ⟶ T) :
    F.fixedChange u b ⋙ F.fixedChange u c ≅ F.fixedChange u (b ≫ c) :=
  nativeTransportTower (F.interchange b u) (F.interchange c u) (F.interchange (b ≫ c) u)
    (F.coefficientComposition b c P) (F.coefficientComposition b c Q)
    (F.interchange_coefficientComposition b c u)

end SHIGURE.SemanticChanges.CoefficientTheoryFamily

namespace SHIGURE.SemanticChanges.CoefficientTheoryFamily
open CategoryTheory FixedPrimitiveChange EvaluatedTransport

variable {B J : Type*} [Category* B] [Category* J]
  (F : CoefficientTheoryFamily B J) {P Q : J} (u : P ⟶ Q)
  {A : B → Type*} [∀ R, Category* (A R)]
  (E : ∀ R, A R ≌ Core (NativeComma (F.theoryPullback R u))) {R S T : B}

/-- Theorem 7.6. Read the coefficient action through the given primitive
evaluations at each coefficient object. -/
def fixedPresentation (b : R ⟶ S) := presentTransport (E R) (E S) (F.fixedChange u b)

/-- Theorem 7.6. Actual naturality on all comparisons, using the target counit. -/
def fixedPresentationEvaluation (b : R ⟶ S) :
    F.fixedPresentation u E b ⋙ (E S).functor ≅ (E R).functor ⋙ F.fixedChange u b :=
  presentTransportEvaluation (E R) (E S) (F.fixedChange u b)

/-- Theorem 7.6. Evaluation reflects the coefficient unit of Setting 7.1. -/
def fixedPresentationUnit (R : B) : F.fixedPresentation u E (𝟙 R) ≅ 𝟭 _ :=
  lift (Functor.FullyFaithful.ofFullyFaithful (E R).functor)
    (F.fixedPresentationEvaluation u E (𝟙 R)) (unit (E R).functor) (F.fixedChangeUnit u R)

/-- Theorem 7.6. Evaluation of the unit gives the original unit modification. -/
theorem fixedPresentationUnit_paste (R : B) :
    Functor.isoWhiskerRight (F.fixedPresentationUnit u E R) (E R).functor ≪≫ unit (E R).functor =
      F.fixedPresentationEvaluation u E (𝟙 R) ≪≫
        Functor.isoWhiskerLeft (E R).functor (F.fixedChangeUnit u R) :=
  lift_paste (Functor.FullyFaithful.ofFullyFaithful (E R).functor) _ _ _

/-- Theorem 7.6. Lift the two-stage coefficient comparison, preserving
the original evaluation at the intermediate coefficient object. -/
def fixedPresentationComposition (b : R ⟶ S) (c : S ⟶ T) :
    F.fixedPresentation u E b ⋙ F.fixedPresentation u E c ≅ F.fixedPresentation u E (b ≫ c) :=
  lift (Functor.FullyFaithful.ofFullyFaithful (E T).functor)
    (paste (F.fixedPresentationEvaluation u E b) (F.fixedPresentationEvaluation u E c))
    (F.fixedPresentationEvaluation u E (b ≫ c)) (F.fixedChangeComposition u b c)

/-- Theorem 7.6. Evaluation of the compositor is pasting with the
actual tower of coefficient changes on the independent models. -/
theorem fixedPresentationComposition_paste (b : R ⟶ S) (c : S ⟶ T) :
    Functor.isoWhiskerRight (F.fixedPresentationComposition u E b c) (E T).functor ≪≫
        F.fixedPresentationEvaluation u E (b ≫ c) =
      paste (F.fixedPresentationEvaluation u E b) (F.fixedPresentationEvaluation u E c) ≪≫
        Functor.isoWhiskerLeft (E R).functor (F.fixedChangeComposition u b c) :=
  lift_paste (Functor.FullyFaithful.ofFullyFaithful (E T).functor) _ _ _

end SHIGURE.SemanticChanges.CoefficientTheoryFamily
