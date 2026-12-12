import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPathAction

/-! # Complete path actions for strict context diagrams

## Implementation notes

Theorem 7.7. Strict equalities of the original restriction functors become
isomorphisms on the paths. Reduce the three model coherence equations to
composites of equality transports before using the same path construction
as for coefficients.
-/

noncomputable section
universe u v w
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges

/-- Theorem 7.7. A strict diagram of model restrictions acts on primitive
paths by the lifted unit and tower of the original functors. -/
def strictPathAction {B : Type*} [Category* B]
    (C : B → Type u) [∀ i, Category.{v} (C i)]
    {P : B → Type w} (a : ∀ i, P i ≃ Arrow (C i))
    (F : ∀ {i j : B}, (i ⟶ j) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) = 𝟭 (C i))
    (comp : ∀ {i j k : B} (f : i ⟶ j) (g : j ⟶ k), F f ⋙ F g = F (f ≫ g))
    (n : ℕ) : Pseudofunctor (LocallyDiscrete B) Cat := by
  refine primitivePathAction C a (@F) (fun i => eqToIso (unit i))
    (fun f g => eqToIso (comp f g)) n ?_ ?_ ?_
  · intro i j k l f g h X
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]
  · intro i j f X
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]
  · intro i j f X
    simp only [eqToIso.hom, eqToHom_app, eqToHom_trans]

end SHIGURE.PolynomialRealizations.FixedShared
