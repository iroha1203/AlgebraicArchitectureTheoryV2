import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathUnit
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexComparison

/-! # Ordinal naturality of the path unit

## Implementation notes

Theorem 7.7. Reuse the two evaluations of each lifted cell. Replacing
the primitive action by a conjugate of the nerve action would require
an extra identification with the map on the original edge records.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges RawArrowPaths EvaluatedTransport

universe u v w

variable {A : Type u} [Category.{v} A] {P : Type w} (a : P ≃ Arrow A)

/-- Theorem 7.7. Reindexing respects the comparison with the identity. -/
theorem pathUnit_simplex (F : A ⥤ A) (η : F ≅ 𝟭 A) {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedTransportComparisonSimplexLaw (pathEquivalence a) (pathEquivalence a)
      (F := F) (G := 𝟭 A) (RawArrowPaths.map a a F) (fun _ => 𝟭 _)
      (map_evaluation a a F) (fun r => unit (pathEquivalence a r).functor)
      (pathUnit a η) θ :=
  evaluatedTransportComparison_simplex (pathEquivalence a) (pathEquivalence a)
    η (RawArrowPaths.map a a F) (fun _ => 𝟭 _)
    (map_evaluation a a F) (fun r => unit (pathEquivalence a r).functor) θ

end SHIGURE.PolynomialRealizations.FixedShared
