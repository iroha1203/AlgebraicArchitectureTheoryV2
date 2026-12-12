import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathTower
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportNerveCoherence
import Formal.SHIGURE.Part3.SemanticChanges.CatPseudofunctorOfIsomorphismComparisons

/-! # Acting on paths with primitive edge coordinates

## Implementation notes

For Theorem 7.7 the model action and its pointwise unit and composition
equations are given over an ordinary base. The paths use precisely the
two comparisons lifted through evaluation for the interchange laws.
Transporting a new action along the nerve equivalence would require
a separate comparison with the given maps of primitive edges and
their gluing isomorphisms. Reflecting the laws along evaluation keeps
RawArrowPaths.map, pathUnit and pathTower as the action itself.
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
local notation "square[" f "]" => map_evaluation (a _) (a _) (F f) n
local notation "read[" i "]" =>
  Functor.FullyFaithful.ofFullyFaithful (Equivalence.functor (pathEquivalence (a i) n))

/-- Theorem 7.7. The model associativity and two triangles suffice for
the full pseudofunctor on paths with independent primitive edges. -/
def primitivePathAction
    (assoc : ∀ {i j k l : B} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) (X : C i),
      (F h).map ((κ f g).hom.app X) ≫ (κ (f ≫ g) h).hom.app X ≫
        eqToHom (congrArg (fun b : i ⟶ l => (F b).obj X) (Category.assoc f g h)) =
        (κ g h).hom.app ((F f).obj X) ≫ (κ f (g ≫ h)).hom.app X)
    (left : ∀ {i j : B} (f : i ⟶ j) (X : C i),
      (κ (𝟙 i) f).hom.app X ≫ eqToHom (congrArg (fun b : i ⟶ j => (F b).obj X)
        (Category.id_comp f)) = (F f).map ((η i).hom.app X))
    (right : ∀ {i j : B} (f : i ⟶ j) (X : C i),
      (κ f (𝟙 j)).hom.app X ≫ eqToHom (congrArg (fun b : i ⟶ j => (F b).obj X)
        (Category.comp_id f)) = (η j).hom.app ((F f).obj X)) :
    Pseudofunctor (LocallyDiscrete B) Cat := by
  refine catPseudofunctorOfIsomorphismComparisons
    (fun i : B => Cat.of (Paths (a i) n)) (fun f => paths[f])
    (fun i => pathUnit (a i) (η i) n)
    (fun f g => pathTower (a _) (a _) (a _) (κ f g) n) ?_ ?_ ?_
  · intro i j k l f g h
    exact lift_nerve_composition_coherence n read[k] read[l] square[f] square[g] square[h]
      square[f ≫ g] square[g ≫ h] square[(f ≫ g) ≫ h] square[f ≫ (g ≫ h)]
      (congrArg (fun b : i ⟶ l => paths[b]) (Category.assoc f g h))
      (congrArg (fun b : i ⟶ l => F b) (Category.assoc f g h))
      (congr_arg_heq (fun b : i ⟶ l => square[b]) (Category.assoc f g h))
      (κ f g) (κ g h) (κ (f ≫ g) h) (κ f (g ≫ h)) (assoc f g h)
  · intro i j f
    exact lift_nerve_left_unit_coherence n read[i] read[j] square[𝟙 i] square[f] square[𝟙 i ≫ f]
      (congrArg (fun b : i ⟶ j => paths[b]) (Category.id_comp f))
      (congrArg (fun b : i ⟶ j => F b) (Category.id_comp f))
      (congr_arg_heq (fun b : i ⟶ j => square[b]) (Category.id_comp f))
      (η i) (κ (𝟙 i) f) (left f)
  · intro i j f
    exact lift_nerve_right_unit_coherence n read[j] square[f] square[𝟙 j] square[f ≫ 𝟙 j]
      (congrArg (fun b : i ⟶ j => paths[b]) (Category.comp_id f))
      (congrArg (fun b : i ⟶ j => F b) (Category.comp_id f))
      (congr_arg_heq (fun b : i ⟶ j => square[b]) (Category.comp_id f))
      (η j) (κ f (𝟙 j)) (right f)

end SHIGURE.PolynomialRealizations.FixedShared
