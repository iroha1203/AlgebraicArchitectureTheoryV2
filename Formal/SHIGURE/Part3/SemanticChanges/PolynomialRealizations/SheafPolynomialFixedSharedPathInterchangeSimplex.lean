import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathInterchange
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexRouteComparison

/-! # Reindexing the mixed comparison on primitive paths

## Implementation notes

Theorem 7.7. Use the two pasted evaluations that define the actual
comparison. Keeping both two-step routes visible avoids expanding path
categories to compare a composite with successive postcomposition.
These maps agree definitionally, including on morphisms of chains.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory SemanticChanges RawArrowPaths EvaluatedTransport

universe u v w

variable {A B C D : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D]
  {P Q R S : Type w} (a : P ≃ Arrow A) (b : Q ≃ Arrow B) (c : R ≃ Arrow C) (d : S ≃ Arrow D)
  (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ C) (K : C ⥤ D) (χ : F ⋙ G ≅ H ⋙ K)

local notation "leftRoute" => fun n => RawArrowPaths.map a b F n ⋙ RawArrowPaths.map b d G n
local notation "rightRoute" => fun n => RawArrowPaths.map a c H n ⋙ RawArrowPaths.map c d K n
local notation "leftEval" =>
  fun n => paste (map_evaluation a b F n) (map_evaluation b d G n)
local notation "rightEval" =>
  fun n => paste (map_evaluation a c H n) (map_evaluation c d K n)

/-- Theorem 7.7. Every ordinal operation intertwines the actual
two-step comparisons on the source and target primitive paths. -/
theorem pathInterchange_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedTransportRouteComparisonSimplexLaw (pathEquivalence a) (pathEquivalence d)
      F G H K leftRoute rightRoute leftEval rightEval
      (fun r => (pathInterchange a b c d F G H K χ r).iso) θ :=
  evaluatedTransportComparison_simplex (pathEquivalence a) (pathEquivalence d)
    χ leftRoute rightRoute leftEval rightEval θ

end SHIGURE.PolynomialRealizations.FixedShared
