import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaTransport
import Formal.SHIGURE.Part3.SemanticChanges.TensorPrimitiveFixedComparisons
import Formal.SHIGURE.Part3.SemanticChanges.TensorChosenContextAdapter

/-! # 定理7.6 の通常 Tensor における固定一解釈の係数変更・文脈対制限

## Implementation notes

設定7.1 の固定解釈の場合を、理論圏全体の代表・文脈族を要求せずに扱う。 -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory

variable {k : Type u} [CommRing k] {P Q : Presentation k} (i : Interpretation P Q)

/-- Theorem 7.6 tensor coefficient cell. The model pullback square for one interpretation aligns
scalar extension on primitive maps and their endpoint comparisons. -/
def primitiveCoefficientEvaluation {R S : CommAlgCat.{u} k} (b : R ⟶ S) :=
  FixedPrimitiveChange.transportEvaluation (F := modelPullback i R) (G := modelPullback i S)
    (PrimitiveModelMap.modelHomEquiv (R := R) i) (PrimitiveModelMap.modelHomEquiv (R := S) i)
    (coefficientChange P b) (coefficientChange Q b) (eqToIso (model_coefficient_square i b))

variable {U V : Context P} {X Y : Context Q}
  (a : U ≤ V) (b : X ≤ Y) (small : Supported i U X) (large : Supported i V Y)
  (R : CommAlgCat.{u} k)

/-- Construction 7.5 tensor restriction lemma. Support at both context pairs gives a representative
square whose pullback acts on all model maps. -/
theorem primitiveContextSquare :
    modelPullback (restrictedInterpretation i V Y large) R ⋙ Context.models a R =
      Context.models b R ⋙ modelPullback (restrictedInterpretation i U X small) R :=
  (modelPullback_comp (Context.between a) (restrictedInterpretation i V Y large) R).trans
    ((modelPullback_of_arrow_eq _ _ (Context.representativeSquare i a b small large) R).trans
      (modelPullback_comp (restrictedInterpretation i U X small) (Context.between b) R).symm)

/-- Theorem 7.6 tensor context cell. Use the two endpoint inclusions and the supported pullback
square to compare primitive evaluation across restriction. -/
def primitiveContextEvaluation :=
  FixedPrimitiveChange.transportEvaluation (F := modelPullback (restrictedInterpretation i V Y large) R)
    (G := modelPullback (restrictedInterpretation i U X small) R)
    (PrimitiveModelMap.modelHomEquiv (R := R) (restrictedInterpretation i V Y large))
    (PrimitiveModelMap.modelHomEquiv (R := R) (restrictedInterpretation i U X small))
    (Context.models a R) (Context.models b R) (eqToIso (primitiveContextSquare i a b small large R))

end SHIGURE.SemanticChanges.TensorTheory
