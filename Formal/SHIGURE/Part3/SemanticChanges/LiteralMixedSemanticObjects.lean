import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomEquivalence

/-! # All actual mixed objects and all original semantic-arrow data

Theorem 7.6 combines whole mixed-model readback with the entire original
FixedHom set. The target below is the ordinary dependent sum of independent
fixed endpoints and actual semantic arrows, with no extra representative,
chosen comparison isomorphism, or generated-map condition.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- All independent fixed endpoints and every actual quotient-valued semantic arrow of Theorem 7.6. -/
abbrev SemanticComparisonData (f : P ⟶ Q) (D : Structure K) :=
  Σ A : P.fixedModels D, Σ B : Q.fixedModels D,
    FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)

/-- Theorem 7.6 object equivalence retaining every actual mixed object and every original semantic arrow. -/
def comparisonSemanticDataEquiv (f : P ⟶ Q) (D : Structure K) :
    ComparisonFixedModel f D ≃ SemanticComparisonData f D :=
  (comparisonDataEquiv f D).trans
    (Equiv.sigmaCongrRight fun A => Equiv.sigmaCongrRight fun B => fixedHomEquiv f D A B)

/-- Semantic-object API: the complete source is the directly read original fixed model. -/
theorem comparisonSemanticDataEquiv_source (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    (comparisonSemanticDataEquiv f D C).1 = readSource f D C := rfl

/-- Semantic-object API: the complete independent target is the directly read other fixed model. -/
theorem comparisonSemanticDataEquiv_target (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    (comparisonSemanticDataEquiv f D C).2.1 = readTarget f D C := rfl

/-- Semantic-object API: the entire resulting FixedHom uses exactly the original read H and its generated primitive equations. -/
theorem comparisonSemanticDataEquiv_hom (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    (comparisonSemanticDataEquiv f D C).2.2 =
      toFixedHom f D (readSource f D C) (readTarget f D C) (readVariableMaps f D C)
        (readPreserves f D C) := rfl

/-- Every original semantic-arrow triple is recovered as whole data after the two directions. -/
theorem comparisonSemanticDataEquiv_right_inverse (f : P ⟶ Q) (D : Structure K)
    (X : SemanticComparisonData f D) :
    comparisonSemanticDataEquiv f D ((comparisonSemanticDataEquiv f D).symm X) = X :=
  (comparisonSemanticDataEquiv f D).apply_symm_apply X

/-- Every actual mixed fixed model is recovered in its entirety after semantic-arrow readback and assembly. -/
theorem comparisonSemanticDataEquiv_left_inverse (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    (comparisonSemanticDataEquiv f D).symm (comparisonSemanticDataEquiv f D C) = C :=
  (comparisonSemanticDataEquiv f D).symm_apply_apply C

end SHIGURE.SemanticChanges.LiteralMixed
