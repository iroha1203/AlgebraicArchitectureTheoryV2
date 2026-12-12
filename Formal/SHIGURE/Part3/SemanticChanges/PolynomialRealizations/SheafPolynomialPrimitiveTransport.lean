import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveComparisonEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily

/-!
# Theorem 7.6 for the independent primitive sheaf comparisons

## Implementation notes

Use the comma action on both independently given models and all their
isomorphisms. A single supported pair of contexts need not extend to a
family indexed by a larger theory category. The square is constructed
from the two supports of the given translation.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange

open AlgebraicGeometry CategoryTheory SemanticChanges DeclarationContext SheafContextFamilies

variable {X Y : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Theorem 7.6. Evaluation commutes with pullback along every scheme map
on the whole fixed-interpretation primitive groupoid. -/
def coefficientEvaluation (i : Interpretation S T) (f : Y ⟶ X) :=
  FixedPrimitiveChange.presentTransportEvaluation (comparisonEquivalence X i)
    (comparisonEquivalence Y i)
    (FixedPrimitiveChange.nativeTransport (F := interpretationPullbackFunctor (X := X) i)
      (G := interpretationPullbackFunctor (X := Y) i) (pullbackFunctor f) (pullbackFunctor f)
      (eqToIso (interpretation_coefficient_square f i)))

variable {P Q : PrimitivePresentation.{u}}
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
    [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
    {I : Interpretation P.theory Q.theory}
    {U Ub : DeclarationContext P} {V Vb : DeclarationContext Q}

/-- Theorem 7.6. Retain the specified translation independently at
each pair of contexts and restrict every native sheaf comparison. -/
def contextEvaluation (X : Scheme.{u}) (small : SetTheory.RepresentativeSupported I U V)
    (large : SetTheory.RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb) :=
  FixedPrimitiveChange.presentTransportEvaluation
    (comparisonEquivalence X large.restrictedInterpretation)
    (comparisonEquivalence X small.restrictedInterpretation)
    (FixedPrimitiveChange.nativeTransport
      (F := interpretationPullbackFunctor (X := X) large.restrictedInterpretation)
      (G := interpretationPullbackFunctor (X := X) small.restrictedInterpretation)
      (contextRestrictionFunctor hU) (contextRestrictionFunctor hV)
      (eqToIso (supported_context_square small large hU hV)))

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange
