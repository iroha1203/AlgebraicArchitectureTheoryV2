import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # The actual refixed coefficient unit on every ordinary Tensor path -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- Select the algebra of a rooted extension for the identity scalar comparison on its fixed paths
in Theorem 7.7. -/
private abbrev coefficientTarget (S : Under R) := S.right

local notation "evaluatePaths[" S "," n "]" =>
  Equivalence.functor (fixedRawPathsEquivalence E names rep rep_eq kept (coefficientTarget S) (rootedData data S) n)
local notation "paths[" f "," n "]" => rootedRawPathCoefficient E names rep rep_eq kept data f n
local notation "pathSquare[" f "," n "]" => rootedRawPathCoefficient_evaluation E names rep rep_eq kept data f n
local notation "coefficients" f => rootedTotalCoefficient E names rep rep_eq kept data f

/-- The actual refixed coefficient unit on the whole ordinary tensor nerve. -/
def rootedTotalCoefficientNerveUnit (S : Under R) (n : ℕ) :
    changeNerveMap (coefficients (𝟙 S)) n ≅ 𝟭 _ :=
  changeNerveMapIso (rootedTotalCoefficientUnit E names rep rep_eq kept data S) n

/-- The path unit evaluates to the original native unit, via full faithfulness of reconstruction. -/
def rootedRawPathCoefficientUnit (S : Under R) (n : ℕ) :
    paths[(𝟙 S), n] ≅ 𝟭 (FixedRawPaths E names rep rep_eq kept S.right (rootedData data S) n) :=
  EvaluatedTransport.lift (Functor.FullyFaithful.ofFullyFaithful (evaluatePaths[S, n]))
    (pathSquare[(𝟙 S), n]) (EvaluatedTransport.unit (evaluatePaths[S, n]))
    (rootedTotalCoefficientNerveUnit E names rep rep_eq kept data S n)

/-- Evaluation of the raw unit retains the whole original unit. -/
theorem rootedRawPathCoefficientUnit_paste (S : Under R) (n : ℕ) :
    Functor.isoWhiskerRight (rootedRawPathCoefficientUnit E names rep rep_eq kept data S n)
        (evaluatePaths[S, n]) ≪≫ EvaluatedTransport.unit (evaluatePaths[S, n]) =
      pathSquare[(𝟙 S), n] ≪≫ Functor.isoWhiskerLeft (evaluatePaths[S, n])
        (rootedTotalCoefficientNerveUnit E names rep rep_eq kept data S n) :=
  EvaluatedTransport.lift_paste (Functor.FullyFaithful.ofFullyFaithful (evaluatePaths[S, n])) _ _ _

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
