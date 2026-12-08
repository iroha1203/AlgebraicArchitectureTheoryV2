import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedTotalCoefficientTower
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # The actual refixed coefficient tower on every ordinary Tensor path -/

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

private abbrev coefficientTarget (S : Under R) := S.right

local notation "evaluatePaths[" S "," n "]" =>
  Equivalence.functor (fixedRawPathsEquivalence E names rep rep_eq kept (coefficientTarget S) (rootedData data S) n)
local notation "paths[" f "," n "]" => rootedRawPathCoefficient E names rep rep_eq kept data f n
local notation "pathSquare[" f "," n "]" => rootedRawPathCoefficient_evaluation E names rep rep_eq kept data f n
local notation "coefficients" f => rootedTotalCoefficient E names rep rep_eq kept data f

/-- The actual refixed two-step coefficient comparison on the whole ordinary tensor nerve. -/
def rootedTotalCoefficientNerveTower {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) (n : ℕ) :
    changeNerveMap (coefficients f) n ⋙ changeNerveMap (coefficients g) n ≅
      changeNerveMap (coefficients (f ≫ g)) n :=
  changeNerveMapIso (rootedTotalCoefficientTower E names rep rep_eq kept data f g) n

/-- The path compositor compares pasted and direct native coefficient change on full primitive paths. -/
def rootedRawPathCoefficientTower {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) (n : ℕ) :
    paths[f, n] ⋙ paths[g, n] ≅ paths[(f ≫ g), n] :=
  EvaluatedTransport.lift (Functor.FullyFaithful.ofFullyFaithful (evaluatePaths[U, n]))
    (EvaluatedTransport.paste (pathSquare[f, n]) (pathSquare[g, n]))
    (pathSquare[(f ≫ g), n]) (rootedTotalCoefficientNerveTower E names rep rep_eq kept data f g n)

/-- Evaluation of the raw compositor uses the original native coefficient tower on all comparisons. -/
theorem rootedRawPathCoefficientTower_paste {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U) (n : ℕ) :
    Functor.isoWhiskerRight (rootedRawPathCoefficientTower E names rep rep_eq kept data f g n)
        (evaluatePaths[U, n]) ≪≫ pathSquare[(f ≫ g), n] =
      EvaluatedTransport.paste (pathSquare[f, n]) (pathSquare[g, n]) ≪≫
        Functor.isoWhiskerLeft (evaluatePaths[S, n])
          (rootedTotalCoefficientNerveTower E names rep rep_eq kept data f g n) :=
  EvaluatedTransport.lift_paste (Functor.FullyFaithful.ofFullyFaithful (evaluatePaths[U, n])) _ _ _

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
