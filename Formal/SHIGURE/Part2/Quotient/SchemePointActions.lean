import Formal.SHIGURE.Part2.Quotient.SchemeTorsors

/-! # Native scheme actions from their actual functor of points

Naturality and the ordinary pointwise unit and multiplication identities
give the native scheme action diagrams by the universal product points.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

noncomputable section
universe u

/-- Natural pointwise action evaluated at a pair of test morphisms. -/
private theorem pointAction_eval {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X G : C) (a : ∀ T : C, (T ⟶ X) → (T ⟶ G) → (T ⟶ X))
    (hn : ∀ {U T : C} (f : U ⟶ T) (x : T ⟶ X) (g : T ⟶ G),
      a U (f ≫ x) (f ≫ g) = f ≫ a T x g)
    {T : C} (x : T ⟶ X) (g : T ⟶ G) :
    CartesianMonoidalCategory.lift x g ≫
      a (X ⊗ G) (CartesianMonoidalCategory.fst X G) (CartesianMonoidalCategory.snd X G) =
        a T x g := by
  rw [← hn]
  simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]

/-- The natural pointwise right unit law gives the native action unit diagram. -/
private theorem pointAction_unit {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X G : C) [MonObj G]
    (a : ∀ T : C, (T ⟶ X) → (T ⟶ G) → (T ⟶ X))
    (hn : ∀ {U T : C} (f : U ⟶ T) (x : T ⟶ X) (g : T ⟶ G),
      a U (f ≫ x) (f ≫ g) = f ≫ a T x g)
    (hu : ∀ (T : C) (x : T ⟶ X),
      a T x (CartesianMonoidalCategory.toUnit T ≫ MonObj.one) = x) :
    (ρ_ X).inv ≫ (𝟙 X ⊗ₘ MonObj.one) ≫
      a (X ⊗ G) (CartesianMonoidalCategory.fst X G) (CartesianMonoidalCategory.snd X G) = 𝟙 X := by
  rw [← Category.assoc, ← hn]
  simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
    CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
    CartesianMonoidalCategory.rightUnitor_inv_fst,
    CartesianMonoidalCategory.rightUnitor_inv_snd_assoc] using hu X (𝟙 X)

/-- Pointwise multiplication compatibility gives the native right action
associativity diagram, by evaluating on the three universal projections. -/
private theorem pointAction_assoc {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X G : C) [MonObj G]
    (a : ∀ T : C, (T ⟶ X) → (T ⟶ G) → (T ⟶ X))
    (hn : ∀ {U T : C} (f : U ⟶ T) (x : T ⟶ X) (g : T ⟶ G),
      a U (f ≫ x) (f ≫ g) = f ≫ a T x g)
    (hm : ∀ (T : C) (x : T ⟶ X) (g h : T ⟶ G),
      a T x (CartesianMonoidalCategory.lift g h ≫ MonObj.mul) = a T (a T x g) h) :
    (α_ X G G).hom ≫ (𝟙 X ⊗ₘ MonObj.mul) ≫
      a (X ⊗ G) (CartesianMonoidalCategory.fst X G) (CartesianMonoidalCategory.snd X G) =
      (a (X ⊗ G) (CartesianMonoidalCategory.fst X G) (CartesianMonoidalCategory.snd X G) ⊗ₘ 𝟙 G) ≫
        a (X ⊗ G) (CartesianMonoidalCategory.fst X G) (CartesianMonoidalCategory.snd X G) := by
  let D := (X ⊗ G) ⊗ G
  let x : D ⟶ X := CartesianMonoidalCategory.fst (X ⊗ G) G ≫ CartesianMonoidalCategory.fst X G
  let g : D ⟶ G := CartesianMonoidalCategory.fst (X ⊗ G) G ≫ CartesianMonoidalCategory.snd X G
  let h : D ⟶ G := CartesianMonoidalCategory.snd (X ⊗ G) G
  have hl : (α_ X G G).hom ≫ (𝟙 X ⊗ₘ MonObj.mul) =
      CartesianMonoidalCategory.lift x (CartesianMonoidalCategory.lift g h ≫ MonObj.mul) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        Category.comp_id, CartesianMonoidalCategory.associator_hom_fst,
        CartesianMonoidalCategory.lift_fst, x]
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc]
      apply congrArg (fun t : D ⟶ G ⊗ G => t ≫ MonObj.mul)
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_fst,
          CartesianMonoidalCategory.lift_fst, g]
      · simp only [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_snd,
          CartesianMonoidalCategory.lift_snd, h]
  have hr : (a (X ⊗ G) (CartesianMonoidalCategory.fst X G)
      (CartesianMonoidalCategory.snd X G) ⊗ₘ 𝟙 G) =
        CartesianMonoidalCategory.lift (a D x g) h := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst]
      exact (hn (CartesianMonoidalCategory.fst (X ⊗ G) G) _ _).symm
    · simp only [CartesianMonoidalCategory.tensorHom_snd, Category.comp_id,
        CartesianMonoidalCategory.lift_snd, h]
  rw [← Category.assoc, hl, hr, pointAction_eval X G a hn, pointAction_eval X G a hn]
  exact hm D x g h

/-- A natural action on all actual test morphisms constructs the native
scheme action; its diagrams are discharged by the pointwise identities. -/
def RightSchemeAction.ofPoints {S : Scheme.{u}} (G : Grp (Over S)) (X : Over S)
    (a : ∀ T : Over S, (T ⟶ X) → (T ⟶ G.X) → (T ⟶ X))
    (hn : ∀ {U T : Over S} (f : U ⟶ T) (x : T ⟶ X) (g : T ⟶ G.X),
      a U (f ≫ x) (f ≫ g) = f ≫ a T x g)
    (hu : ∀ (T : Over S) (x : T ⟶ X),
      a T x (CartesianMonoidalCategory.toUnit T ≫ MonObj.one) = x)
    (hm : ∀ (T : Over S) (x : T ⟶ X) (g h : T ⟶ G.X),
      a T x (CartesianMonoidalCategory.lift g h ≫ MonObj.mul) = a T (a T x g) h) :
    RightSchemeAction G X where
  action := a (X ⊗ G.X) (CartesianMonoidalCategory.fst X G.X) (CartesianMonoidalCategory.snd X G.X)
  unit := pointAction_unit X G.X a hn hu
  assoc := pointAction_assoc X G.X a hn hm

end

end SHIGURE.StackGeometry
