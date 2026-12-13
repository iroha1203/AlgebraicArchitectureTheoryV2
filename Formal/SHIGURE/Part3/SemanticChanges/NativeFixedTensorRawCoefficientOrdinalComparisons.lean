import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexComposite
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficientTower

/-! # Ordinal naturality of the original raw Tensor coefficient unit and tower

## Implementation notes

The original full comparison is used at all degrees. Each ordinal square
uses its existing coefficient evaluation or the pasted evaluation of both
coefficient transports, so the endpoint comparisons agree with the ones
used by the raw unit and tower themselves. The one-sided nerve composition
is identified in abstract categories before specializing the Tensor tower.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

namespace TensorTheory.NamedDataIso

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- Read the algebra under the fixed base from its structure map for ordinal comparisons with the
unit and tower in Theorem 7.7. -/
private abbrev coefficientTarget (S : Under R) := S.right

local notation "atTotal[" S "]" =>
  FixedTotal E names rep rep_eq kept (coefficientTarget S) (rootedData data S)
local notation "atRaw[" S "," n "]" =>
  FixedRawPaths E names rep rep_eq kept (coefficientTarget S) (rootedData data S) n
local notation "readPaths[" S "]" =>
  fixedRawPathsEquivalence E names rep rep_eq kept (coefficientTarget S) (rootedData data S)
local notation "paths[" f "]" => rootedRawPathCoefficient E names rep rep_eq kept data f
local notation "square[" f "]" => rootedRawPathCoefficient_evaluation E names rep rep_eq kept data f
local notation "native[" f "]" => rootedTotalCoefficient E names rep rep_eq kept data f
local notation "identityPaths[" S "]" => fun n => 𝟭 (atRaw[S, n])
local notation "identitySquare[" S "]" => fun n =>
  EvaluatedTransport.unit (Equivalence.functor ((readPaths[S]) n))
local notation "rawUnit[" S "]" => rootedRawPathCoefficientUnit E names rep rep_eq kept data S
local notation "nativeUnit[" S "]" => rootedTotalCoefficientUnit E names rep rep_eq kept data S

/-- The original unit commutes with arbitrary ordinal operations on actual raw paths. -/
theorem rootedRawPathCoefficientUnit_simplex (S : Under R) {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedTransportComparisonSimplexLaw (readPaths[S]) (readPaths[S]) (F := native[𝟙 S])
      (G := 𝟭 (atTotal[S])) (paths[𝟙 S]) (identityPaths[S]) (square[𝟙 S]) (identitySquare[S])
      (rawUnit[S]) θ :=
  evaluatedTransportComparison_simplex (readPaths[S]) (readPaths[S]) (F := native[𝟙 S])
    (G := 𝟭 (atTotal[S])) (nativeUnit[S]) (paths[𝟙 S]) (identityPaths[S])
    (square[𝟙 S]) (identitySquare[S]) θ

local notation "together[" f "," g "]" => fun n => paths[f] n ⋙ paths[g] n
local notation "togetherSquare[" f "," g "]" => fun n =>
  EvaluatedTransport.paste (square[f] n) (square[g] n)
local notation "rawTower[" f "," g "]" => rootedRawPathCoefficientTower E names rep rep_eq kept data f g
local notation "nativeTower[" f "," g "]" => rootedTotalCoefficientTower E names rep rep_eq kept data f g

/-- The original tower comparison commutes with arbitrary ordinal operations on actual raw paths. -/
theorem rootedRawPathCoefficientTower_simplex {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedTransportCompositeSimplexLaw (readPaths[S]) (readPaths[U])
      (native[f]) (native[g]) (native[f ≫ g]) (together[f, g]) (paths[f ≫ g])
      (togetherSquare[f, g]) (square[f ≫ g]) (rawTower[f, g]) θ :=
  evaluatedTransportComposite_simplex (readPaths[S]) (readPaths[U])
    (native[f]) (native[g]) (native[f ≫ g]) (together[f, g]) (paths[f ≫ g])
    (togetherSquare[f, g]) (square[f ≫ g]) (nativeTower[f, g]) θ

end TensorTheory.NamedDataIso

end SHIGURE.SemanticChanges
