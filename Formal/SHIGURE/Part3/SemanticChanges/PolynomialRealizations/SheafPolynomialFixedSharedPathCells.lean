import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathAction

/-! # Original transport, unit and composition cells on complete paths

## Implementation notes

Theorem 7.7. Read the action before instantiating the model categories.
Both variance conventions use the same underlying path action.
-/

noncomputable section

universe u v w
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges RawArrowPaths EvaluatedTransport

variable {B : Type*} [Category* B] (C : B → Type u) [∀ i, Category.{v} (C i)]
    {P : B → Type w} (a : ∀ i, P i ≃ Arrow (C i))
    (F : ∀ {i j : B}, (i ⟶ j) → (C i ⥤ C j))
    (η : ∀ i : B, F (𝟙 i) ≅ 𝟭 (C i))
    (κ : ∀ {i j k : B} (f : i ⟶ j) (g : j ⟶ k), F f ⋙ F g ≅ F (f ≫ g))

variable (n : ℕ)

local notation "paths[" f "]" => RawArrowPaths.map (a _) (a _) (F f) n

variable
    (assoc : ∀ {i j k l : B} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) (X : C i),
      (F h).map ((κ f g).hom.app X) ≫ (κ (f ≫ g) h).hom.app X ≫
        eqToHom (congrArg (fun b : i ⟶ l => (F b).obj X) (Category.assoc f g h)) =
        (κ g h).hom.app ((F f).obj X) ≫ (κ f (g ≫ h)).hom.app X)
    (left : ∀ {i j : B} (f : i ⟶ j) (X : C i),
      (κ (𝟙 i) f).hom.app X ≫ eqToHom (congrArg (fun b : i ⟶ j => (F b).obj X)
        (Category.id_comp f)) = (F f).map ((η i).hom.app X))
    (right : ∀ {i j : B} (f : i ⟶ j) (X : C i),
      (κ f (𝟙 j)).hom.app X ≫ eqToHom (congrArg (fun b : i ⟶ j => (F b).obj X)
        (Category.comp_id f)) = (η j).hom.app ((F f).obj X))

local notation "act" => primitivePathAction C a (@F) η (@κ) n (@assoc) (@left) (@right)

/-- Theorem 7.7. The path action uses the specified raw transport and the
very same lifted unit and composition as the interchange diagrams. -/
theorem primitivePathAction_cells :
    (∀ {i j : B} (f : i ⟶ j), ((act).map f.toLoc).toFunctor = paths[f]) ∧
    (∀ i : B, Cat.Hom.toNatIso ((act).mapId ⟨i⟩) = pathUnit (a i) (η i) n) ∧
    (∀ {i j k : B} (f : i ⟶ j) (g : j ⟶ k),
      (Cat.Hom.toNatIso ((act).mapComp f.toLoc g.toLoc)).symm =
        pathTower (a i) (a j) (a k) (κ f g) n) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end SHIGURE.PolynomialRealizations.FixedShared
