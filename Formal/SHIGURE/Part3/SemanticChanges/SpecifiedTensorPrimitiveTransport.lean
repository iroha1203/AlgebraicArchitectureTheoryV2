import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaTransport
import Formal.SHIGURE.Part3.SemanticChanges.TensorPrimitiveFixedComparisons
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextAdapter

/-! # Fixed specified-domain interpretations in Theorem 7.6

## Implementation notes

The original coefficient and declaration actions are applied before the
primitive inverse, so the recovered states include the whole submodule data.
A pair of supported contexts suffices for this fixed interpretation.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory

variable {k : Type u} [CommRing k] {P Q : Presentation k} (i : Interpretation P Q)

/-- Theorem 7.6. The fixed comparison equivalence intertwines extension by
any coefficient arrow with the whole native coefficient square. -/
def primitiveCoefficientEvaluation {R S : CommAlgCat.{u} k} (b : R ⟶ S) :=
  FixedPrimitiveChange.transportEvaluation (F := pullback i R) (G := pullback i S)
    (PrimitiveModelMap.modelHomEquiv (R := R) i) (PrimitiveModelMap.modelHomEquiv (R := S) i)
    (coefficientChange P b) (coefficientChange Q b) (eqToIso (coefficient_square i b))

variable {U V : Context P} {X Y : Context Q}
  (a : U ≤ V) (b : X ≤ Y) (small : Supported i U X) (large : Supported i V Y)
  (R : CommAlgCat.{u} k)

/-- Construction 7.5. The same representative at both supported context
pairs gives the actual native square on all original arrows. -/
theorem primitiveContextSquare :
    pullback (restrictRepresentative i V Y large) R ⋙ Context.models a R =
      Context.models b R ⋙ pullback (restrictRepresentative i U X small) R := by
  exact (theory_composition (Context.between a) (restrictRepresentative i V Y large) R).trans
    ((pullback_of_arrow_eq _ _ (Context.representativeSquare i a b small large) R).trans
      (theory_composition (restrictRepresentative i U X small) (Context.between b) R).symm)

/-- Theorem 7.6. The fixed primitive comparison is natural on the two
independent native context inclusions retaining the specified diagrams. -/
def primitiveContextEvaluation :=
  FixedPrimitiveChange.transportEvaluation (F := pullback (restrictRepresentative i V Y large) R)
    (G := pullback (restrictRepresentative i U X small) R)
    (PrimitiveModelMap.modelHomEquiv (R := R) (restrictRepresentative i V Y large))
    (PrimitiveModelMap.modelHomEquiv (R := R) (restrictRepresentative i U X small))
    (Context.models a R) (Context.models b R) (eqToIso (primitiveContextSquare i a b small large R))

end SHIGURE.SemanticChanges.TensorTheory.Specified
