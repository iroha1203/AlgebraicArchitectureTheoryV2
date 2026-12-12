import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedStrictPathAction

/-! # Reading the cells of the strict context action on paths

## Implementation notes

Theorem 7.7. Read the path maps and their actual comparison cells before
substituting the strict diagram of fixed polynomial categories.
-/

noncomputable section
universe u v w
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges

variable {B : Type*} [Category* B]
    (C : B → Type u) [∀ i, Category.{v} (C i)]
    {P : B → Type w} (a : ∀ i, P i ≃ Arrow (C i))
    (F : ∀ {i j : B}, (i ⟶ j) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) = 𝟭 (C i))
    (comp : ∀ {i j k : B} (f : i ⟶ j) (g : j ⟶ k), F f ⋙ F g = F (f ≫ g))
    (n : ℕ)

local notation "act" => strictPathAction C a (@F) unit (@comp) n

/-- Theorem 7.7. The three cells of the path action read the original
restrictions and the lifts of their strict identity and composition. -/
theorem strictPathAction_cells :
    (∀ {i j : B} (f : i ⟶ j), ((act).map f.toLoc).toFunctor =
      RawArrowPaths.map (a i) (a j) (F f) n) ∧
    (∀ i : B, Cat.Hom.toNatIso ((act).mapId ⟨i⟩) = pathUnit (a i) (eqToIso (unit i)) n) ∧
    (∀ {i j k : B} (f : i ⟶ j) (g : j ⟶ k),
      (Cat.Hom.toNatIso ((act).mapComp f.toLoc g.toLoc)).symm =
        pathTower (a i) (a j) (a k) (eqToIso (comp f g)) n) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end SHIGURE.PolynomialRealizations.FixedShared
