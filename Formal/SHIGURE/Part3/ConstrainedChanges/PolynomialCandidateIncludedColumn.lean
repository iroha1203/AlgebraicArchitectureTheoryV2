import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIteratedFreeColumn
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePullbackUnitCell

/-! # Inclusion of a model comparison on marked columns

## Implementation notes

The identity interpretation contributes the same term as the total
identity arrow. Cancel it using functoriality on the target model.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates Pseudofunctor.CoGrothendieck
open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {X Y Z : Scheme.{u}} {n : ℕ}

/-- Theorem 8.6 uses the original state map when including a
comparison in one fiber of the polynomial theory. -/
theorem inclusion_map {S : PolynomialTheory.{u}} {A B : LocallyFreePolynomialModels X S.obj}
    (c : A ⟶ B) {M : X.Modules} (s : S.obj.signature.SortType) (p : M ⟶ A.str.carrier s) :
    map M ((ι (sheafPolynomialDiagramSemantics X) S).map c) ⟨s, p⟩ =
      ⟨s, p ≫ c.onSort s⟩ := by
  let W : TotalCategory (sheafPolynomialDiagramSemantics X) := ⟨S, B⟩
  have h := congrFun (PolynomialCandidateNativePins.map_id M W) ⟨s, p ≫ c.onSort s⟩
  refine Eq.trans ?_ h
  change (⟨s, (p ≫ c.onSort s ≫ (𝟙 W : W ⟶ W).fiber.onSort s) ≫
    eqToHom (pullback_carrier (𝟙 W : W ⟶ W).base W.fiber s)⟩ : Points M W) = _
  rw [← Category.assoc p]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
