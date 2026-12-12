import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathTower
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexComparison

/-! # Ordinal naturality of the path compositor

## Implementation notes

Theorem 7.7. Reuse the two evaluations of each lifted cell. Replacing
the primitive action by a conjugate of the nerve action would require
an extra identification with the map on the original edge records.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges RawArrowPaths EvaluatedTransport

universe u v w

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  {P Q R : Type w} (a : P ≃ Arrow A) (b : Q ≃ Arrow B) (c : R ≃ Arrow C)

/-- Theorem 7.7. Reindexing respects comparison of two successive maps
with the direct map on the complete primitive paths. -/
theorem pathTower_simplex (F : A ⥤ B) (G : B ⥤ C) (H : A ⥤ C)
    (κ : F ⋙ G ≅ H) {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedTransportComparisonSimplexLaw (pathEquivalence a) (pathEquivalence c)
      (F := F ⋙ G) (G := H)
      (fun r => RawArrowPaths.map a b F r ⋙ RawArrowPaths.map b c G r) (RawArrowPaths.map a c H)
      (fun r => paste (map_evaluation a b F r) (map_evaluation b c G r)) (map_evaluation a c H)
      (pathTower a b c κ) θ :=
  evaluatedTransportComparison_simplex (pathEquivalence a) (pathEquivalence c)
    κ (fun r => RawArrowPaths.map a b F r ⋙ RawArrowPaths.map b c G r) (RawArrowPaths.map a c H)
    (fun r => paste (map_evaluation a b F r) (map_evaluation b c G r)) (map_evaluation a c H) θ

end SHIGURE.PolynomialRealizations.FixedShared
