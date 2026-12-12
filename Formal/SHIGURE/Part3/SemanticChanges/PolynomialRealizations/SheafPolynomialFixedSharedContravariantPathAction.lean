import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathAction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientLaws

/-! # Contravariant coefficient action on primitive paths

## Implementation notes

Theorem 7.7 uses the contravariant coefficient laws of the model family.
Convert base variance before substituting the fixed polynomial category.
-/

noncomputable section
universe u v w
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges

/-- Theorem 7.7. Assemble the action on actual primitive paths from the
same three pointwise laws used for the original coefficient action. -/
def contravariantPathAction {B : Type*} [Category* B]
    (C : B → Type u) [∀ i, Category.{v} (C i)]
    {P : B → Type w} (a : ∀ i, P i ≃ Arrow (C i))
    (F : ∀ {i j : B}, (j ⟶ i) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) ≅ 𝟭 (C i))
    (tower : ∀ {i j k : B} (f : j ⟶ i) (g : k ⟶ j), F f ⋙ F g ≅ F (g ≫ f))
    (n : ℕ)
    (assoc : ∀ {i j k l : B} (f : j ⟶ i) (g : k ⟶ j) (h : l ⟶ k) (X : C i),
      CoeffAssoc C (@F) (@tower) f g h X)
    (left : ∀ {i j : B} (f : j ⟶ i) (X : C i), CoeffLeft C (@F) unit (@tower) f X)
    (right : ∀ {i j : B} (f : j ⟶ i) (X : C i), CoeffRight C (@F) unit (@tower) f X) :
    Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat :=
  primitivePathAction (fun i : Bᵒᵖ => C i.unop) (P := fun i => P i.unop)
    (fun i => a i.unop) (fun f => F f.unop) (fun i => unit i.unop)
    (fun f g => tower f.unop g.unop) n
    (fun f g h X => assoc f.unop g.unop h.unop X)
    (fun f X => left f.unop X) (fun f X => right f.unop X)

end SHIGURE.PolynomialRealizations.FixedShared
