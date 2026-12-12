import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextNerve

/-! # Witnessed paths and Segal compatibility of the rooted context comparison

## Implementation notes

The paths of Theorem 7.7 carry isomorphisms between adjacent endpoints.
Comparing only vertices and edges would leave compatibility with these
witnesses to be proved separately. We lift the comparison of complete
chains along the fully faithful inverse of the path equivalence. The
evaluation square then identifies this lift with the original comparison
after gluing, including the chosen endpoint isomorphisms.
-/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeSetFixedTheory

/-- Read a comparison of complete semantic routes on the original
witnessed paths by the inverse of the established path equivalence. -/
private def pathRouteComparison {C E : Type*} [Category* C] [Category* E]
    {L R : C ⥤ E} (χ : L ≅ R) (n : ℕ) :
    changeNervePathsMap L n ≅ changeNervePathsMap R n :=
  EvaluatedTransport.lift
    (Functor.FullyFaithful.ofFullyFaithful (changeNervePathsEquivalence E n).inverse)
    (changePathsToNerveNaturalityIso L n) (changePathsToNerveNaturalityIso R n)
    (changeNerveMapIso χ n)

/-- API for Theorem 7.7. Given the comparison of the two semantic routes
from Theorem 7.6, evaluation of its path lift recovers the comparison on
chains via the naturality isomorphisms of the path equivalence. -/
private theorem pathRouteComparison_evaluation {C E : Type*} [Category* C] [Category* E]
    {L R : C ⥤ E} (χ : L ≅ R) (n : ℕ) :
    Functor.isoWhiskerRight (pathRouteComparison χ n) (changePathsToNerve E n) ≪≫
        changePathsToNerveNaturalityIso R n =
      changePathsToNerveNaturalityIso L n ≪≫
        Functor.isoWhiskerLeft (changePathsToNerve C n) (changeNerveMapIso χ n) :=
  EvaluatedTransport.lift_paste
    (Functor.FullyFaithful.ofFullyFaithful (changeNervePathsEquivalence E n).inverse)
    (changePathsToNerveNaturalityIso L n) (changePathsToNerveNaturalityIso R n)
    (changeNerveMapIso χ n)

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)
variable {S T W : Over X} (f : T ⟶ S) (g : W ⟶ T)

/-- Both complete rooted routes compare on the original independently witnessed paths. -/
def rootedCoefficientContextPaths (n : ℕ) :=
  pathRouteComparison (rootedCoefficientContextIso data D inside f) n

/-- The witnessed path comparison evaluates as the mixed comparison of the same complete chains. -/
theorem rootedCoefficientContextPaths_evaluation (n : ℕ) :
    type_of% (pathRouteComparison_evaluation (rootedCoefficientContextIso data D inside f) n) :=
  pathRouteComparison_evaluation (rootedCoefficientContextIso data D inside f) n

/-- The comparison retains both actual Segal factors and their original gluing iso. -/
theorem rootedCoefficientContextNerve_segal (n : ℕ) :
    type_of% (changeNerveSplitMapIso_naturality (rootedCoefficientContextIso data D inside f) n) :=
  changeNerveSplitMapIso_naturality (rootedCoefficientContextIso data D inside f) n

end SHIGURE.PolynomialRealizations.FixedShared
