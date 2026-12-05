import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonFunctor

/-! # Whole mixed objects and every original comma object

Theorem 7.6 identifies all actual mixed objects with all triples consisting
of independent original endpoints and a semantic arrow.

## Implementation notes

The intermediate equivalence simply changes the dependent-sum presentation
to mathlib's comma structure. It retains each value literally; no chosen
representative or selected comparison arrow enters the construction.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Semantic-object API: independent endpoint/arrow triples are exactly the entire original comma-object type. -/
def semanticDataCommaEquiv (f : P ⟶ Q) (D : Structure K) :
    SemanticComparisonData f D ≃ Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f) where
  toFun X := ⟨X.1, X.2.1, X.2.2⟩
  invFun X := ⟨X.left, X.right, X.hom⟩
  left_inv X := by cases X with | mk A X => cases X; rfl
  right_inv X := by cases X; rfl

/-- Theorem 7.6 object equivalence on all actual mixed objects and every original comma object. -/
def comparisonCommaObjectEquiv (f : P ⟶ Q) (D : Structure K) :
    ComparisonFixedModel f D ≃ Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f) :=
  (comparisonSemanticDataEquiv f D).trans (semanticDataCommaEquiv f D)

/-- Object-equivalence API: forward readback is the whole original comparison-functor object. -/
theorem comparisonCommaObjectEquiv_apply (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    comparisonCommaObjectEquiv f D C = (comparisonFunctor f D).obj C := rfl

/-- Object-equivalence API: inverse assembly retains the whole independently supplied source, target, and arrow triple. -/
theorem comparisonCommaObjectEquiv_symm_semanticData (f : P ⟶ Q) (D : Structure K)
    (X : Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f)) :
    comparisonSemanticDataEquiv f D ((comparisonCommaObjectEquiv f D).symm X) =
      ⟨X.left, X.right, X.hom⟩ :=
  (comparisonSemanticDataEquiv f D).apply_symm_apply _

/-- Object-equivalence API: every original comma object is recovered as a whole after inverse assembly. -/
theorem comparisonCommaObjectEquiv_right_inverse (f : P ⟶ Q) (D : Structure K)
    (X : Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f)) :
    (comparisonFunctor f D).obj ((comparisonCommaObjectEquiv f D).symm X) = X :=
  (comparisonCommaObjectEquiv f D).apply_symm_apply X

/-- Object-equivalence API: every actual original mixed model is recovered as a whole after readback. -/
theorem comparisonCommaObjectEquiv_left_inverse (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    (comparisonCommaObjectEquiv f D).symm ((comparisonFunctor f D).obj C) = C :=
  (comparisonCommaObjectEquiv f D).symm_apply_apply C

end SHIGURE.SemanticChanges.LiteralMixed
