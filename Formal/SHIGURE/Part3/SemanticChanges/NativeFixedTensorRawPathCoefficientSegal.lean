import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPathCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Original ordinary Tensor coefficient transport commutes with Segal evaluation -/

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

/-- Form the fixed total category over a chosen base extension to index the Segal equivalence of
Theorem 7.7. -/
private abbrev rootedFixed (S : Under R) :=
  FixedTotal E names rep rep_eq kept S.right (rootedData data S)

/-- Use the raw path equivalence at each rooted datum to transfer both directions of the Segal
comparison in Theorem 7.7. -/
private noncomputable abbrev rootedPathNerve (S : Under R) (n : ℕ) :=
  fixedRawPathsEquivalence E names rep rep_eq kept S.right (rootedData data S) n

/-- The original primitive paths and the actual two Segal factors keep the same intermediate comparison. -/
noncomputable def rootedRawPathCoefficientSegal (S : Under R) (n : ℕ) :
    FixedRawPaths E names rep rep_eq kept S.right (rootedData data S) (n + 2) ≌
      ChangeNervePair (rootedFixed E names rep rep_eq kept data S) n :=
  evaluatedPathSegal n (rootedPathNerve E names rep rep_eq kept data S (n + 2))

/-- Both original fixed coefficient rows give the expected transport of the whole Segal gluing. -/
noncomputable def rootedRawPathCoefficientSegal_naturality {S T : Under R} (f : S ⟶ T) (n : ℕ) :=
  evaluatedPathSegalNaturality n (rootedTotalCoefficient E names rep rep_eq kept data f)
    (rootedPathNerve E names rep rep_eq kept data S (n + 2))
    (rootedPathNerve E names rep rep_eq kept data T (n + 2))
    (rootedRawPathCoefficient E names rep rep_eq kept data f (n + 2))
    (rootedRawPathCoefficient_evaluation E names rep rep_eq kept data f (n + 2))

/-- Reconstructing the complete raw path from its Segal factors uses the same coefficient comparison. -/
noncomputable def rootedRawPathCoefficientSegal_inverse_naturality {S T : Under R} (f : S ⟶ T) (n : ℕ) :=
  inverseEvaluationNaturality
    (rootedRawPathCoefficientSegal E names rep rep_eq kept data S n)
    (rootedRawPathCoefficientSegal E names rep rep_eq kept data T n)
    (rootedRawPathCoefficientSegal_naturality E names rep rep_eq kept data f n)

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
