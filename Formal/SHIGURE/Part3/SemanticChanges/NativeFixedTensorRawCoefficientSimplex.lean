import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficients

/-! # All original raw ordinal operations commute with actual Tensor coefficient transport -/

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

/-- Use the path equivalence at the rooted shared datum to compare ordinal pullback and coefficient
transport in Theorem 7.7. -/
private abbrev evaluation (S : Under R) :=
  fixedRawPathsEquivalence E names rep rep_eq kept S.right (rootedData data S)

local notation "readPaths[" S "]" => evaluation E names rep rep_eq kept data S
local notation "coefficient" f =>
  rootedTotalCoefficient E names rep rep_eq kept data f
local notation "rawCoefficient" f =>
  rootedRawPathCoefficient E names rep rep_eq kept data f
local notation "coefficientReadout" f =>
  rootedRawPathCoefficient_evaluation E names rep rep_eq kept data f

/-- Every original face and degeneracy is natural in the complete coefficient transport. -/
def rootedRawPathCoefficient_simplex {S T : Under R} (f : S ⟶ T)
    {m n : SimplexCategory} (θ : m ⟶ n) :=
  evaluatedSimplexMap_naturality (readPaths[S]) (readPaths[T]) (coefficient f)
    (rawCoefficient f) (coefficientReadout f) θ

/-- Evaluation of the raw naturality comparison uses the original commuting square. -/
theorem rootedRawPathCoefficient_simplex_paste {S T : Under R} (f : S ⟶ T)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (evaluatedSimplexMap_naturality_paste (readPaths[S]) (readPaths[T]) (coefficient f)
      (rawCoefficient f) (coefficientReadout f) θ) :=
  evaluatedSimplexMap_naturality_paste (readPaths[S]) (readPaths[T]) (coefficient f)
    (rawCoefficient f) (coefficientReadout f) θ

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
