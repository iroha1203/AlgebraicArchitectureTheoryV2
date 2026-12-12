import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContravariantPathAction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathCells

/-! # The induced contravariant cells in the original variance -/

noncomputable section
universe u v w
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges Opposite

variable {B : Type*} [Category* B]
    (C : B → Type u) [∀ i, Category.{v} (C i)]
    {P : B → Type w} (a : ∀ i, P i ≃ Arrow (C i))
    (F : ∀ {i j : B}, (j ⟶ i) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) ≅ 𝟭 (C i))
    (tower : ∀ {i j k : B} (f : j ⟶ i) (g : k ⟶ j), F f ⋙ F g ≅ F (g ≫ f))
    (n : ℕ)
    (assoc : ∀ {i j k l : B} (f : j ⟶ i) (g : k ⟶ j) (h : l ⟶ k) (X : C i),
      CoeffAssoc C (@F) (@tower) f g h X)
    (left : ∀ {i j : B} (f : j ⟶ i) (X : C i), CoeffLeft C (@F) unit (@tower) f X)
    (right : ∀ {i j : B} (f : j ⟶ i) (X : C i), CoeffRight C (@F) unit (@tower) f X)

local notation "act" => contravariantPathAction C a (@F) unit (@tower) n (@assoc) (@left) (@right)

/-- Theorem 7.7. Group the readouts for the original coefficient arrows
without introducing variance conversions at concrete models. -/
theorem contravariantPathAction_cells :
    (∀ {i j : B} (f : j ⟶ i), ((act).map f.op.toLoc).toFunctor =
      RawArrowPaths.map (a i) (a j) (F f) n) ∧
    (∀ i : B, Cat.Hom.toNatIso ((act).mapId ⟨op i⟩) = pathUnit (a i) (unit i) n) ∧
    (∀ {i j k : B} (f : j ⟶ i) (g : k ⟶ j),
      (Cat.Hom.toNatIso ((act).mapComp f.op.toLoc g.op.toLoc)).symm =
        pathTower (a i) (a j) (a k) (tower f g) n) := by
  have r := primitivePathAction_cells (fun i : Bᵒᵖ => C i.unop) (P := fun i => P i.unop)
    (fun i => a i.unop) (fun f => F f.unop) (fun i => unit i.unop)
    (fun f g => tower f.unop g.unop) n
    (fun f g h X => assoc f.unop g.unop h.unop X)
    (fun f X => left f.unop X) (fun f X => right f.unop X)
  exact ⟨fun f => r.1 f.op, fun i => r.2.1 (op i), fun f g => r.2.2 f.op g.op⟩

end SHIGURE.PolynomialRealizations.FixedShared
