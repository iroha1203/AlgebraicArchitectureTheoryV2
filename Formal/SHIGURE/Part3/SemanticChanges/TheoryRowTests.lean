import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly
import Formal.SHIGURE.Part3.SemanticChanges.CatPseudofunctorOfPointwiseComparisons
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-! # Coefficient comparisons across two theory rows

API examples for TheoryRows in Setting 7.1.
A three-element coefficient chain gives two composable proper arrows.
The one-object values isolate the coherence cells of the two rows.

## Implementation notes

All transition and pullback functors are identities. A central automorphism
of the identity functor supplies both the unit and the forward multiplication
of a coherent coefficient action. We may choose it independently at the two
theory vertices. The two modification equations detect different choices.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.TheoryRowExamples

open CategoryTheory

/-- Fixture for Setting 7.1 (TheoryRows).
At each index of Fin 3 the value category is SingleObj G, with automorphism group G. -/
private abbrev G := Multiplicative (ZMod 2)

/-- Fixture for Setting 7.1 (TheoryRows).
Commutativity makes every loop a natural automorphism of the identity. -/
private def twist (z : G) : 𝟭 (SingleObj G) ≅ 𝟭 (SingleObj G) :=
  NatIso.ofComponents (fun _ => {
    hom := z
    inv := show G from z⁻¹
    hom_inv_id := inv_mul_cancel z
    inv_hom_id := mul_inv_cancel z }) (by
      intro X Y f
      let w : G := f
      exact mul_comm z w)

/-- Fixture for Setting 7.1 (TheoryRows).
Every twist gives a genuine action on the three-element coefficient chain.
The same twist in every forward tower makes both unit axioms hold. -/
private def action (z : G) : Pseudofunctor (LocallyDiscrete (Fin 3)) Cat.{0,0} := by
  refine catPseudofunctorOfPointwiseComparisons
    (fun _ : Fin 3 => Cat.of (SingleObj G)) (fun _ => 𝟭 (SingleObj G))
    (fun _ => twist z) (fun _ _ => twist z) ?_ ?_ ?_
  · intro i j k l f g h X
    change (1 * z) * z = z * z
    rw [one_mul]
  · intro i j f X
    change 1 * z = z
    exact one_mul z
  · intro i j f X
    change 1 * z = z
    exact one_mul z

/-- Fixture for Setting 7.1 (TheoryRows).
The theory arrow acts by the identity and hence commutes strictly with
each coefficient functor, independently of the chosen comparison cells. -/
private def rows (z : G) : TheoryRows.{0,0,0,0,0,0} (Fin 3) Bool where
  coeff b := action (if b then z else 1)
  pull := fun _ {_ _} _ => 𝟙 (Cat.of (SingleObj G))
  pull_id _ _ := rfl
  pull_comp := fun _ {_ _ _} _ _ => rfl
  square := fun {_ _} _ {_ _} _ => rfl

/-- Fixture for Setting 7.1 (TheoryRows).
The proper theory inclusion over which the modifications are tested. -/
private abbrev step : false ⟶ true := homOfLE (by decide)

/-- Fixture for Setting 7.1 (TheoryRows).
The first proper coefficient change. -/
private abbrev firstChange : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)

/-- Fixture for Setting 7.1 (TheoryRows).
The second proper coefficient change. -/
private abbrev nextChange : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)

/-- Fixture for Setting 7.1 (TheoryRows).
The generator of the cyclic group of order two. -/
private def flip : G := Multiplicative.ofAdd (1 : ZMod 2)

/-- API lemma for Setting 7.1 (TheoryRows).
The two available twists have different actions on the unique object. -/
private theorem flip_ne : flip ≠ 1 := by
  intro h
  exact one_ne_zero (show (1 : ZMod 2) = 0 from congrArg Multiplicative.toAdd h)

/-- API example for Setting 7.1 (TheoryRows).
The unit modification holds for the identical choices and fails when
only the second coefficient action uses the nonidentity twist. -/
theorem unit_test : (rows 1).UnitAt 0 step ∧ ¬ (rows flip).UnitAt 0 step := by
  constructor
  · apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    rfl
  · intro h
    have e := congrArg (fun a : (𝟙 (Cat.of (SingleObj G))) ⟶ (𝟙 (Cat.of (SingleObj G))) =>
      a.toNatTrans.app (SingleObj.star G)) h
    change 1 * flip = (1 : G) * 1 at e
    exact flip_ne (by simpa only [one_mul] using e)

/-- API example for Setting 7.1 (TheoryRows).
The same two choices are distinguished by composition along two proper
coefficient arrows. The pseudofunctor compositor uses the inverse twist. -/
theorem composition_test :
    (rows 1).CompAt firstChange nextChange step ∧
      ¬ (rows flip).CompAt firstChange nextChange step := by
  constructor
  · apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    change 1 * (1 : G)⁻¹ = (1 : G)⁻¹ * 1
    rw [one_mul, mul_one]
  · intro h
    have e := congrArg (fun a : (𝟙 (Cat.of (SingleObj G))) ⟶ (𝟙 (Cat.of (SingleObj G))) =>
      a.toNatTrans.app (SingleObj.star G)) h
    change 1 * flip⁻¹ = (1 : G)⁻¹ * 1 at e
    rw [one_mul, mul_one] at e
    exact flip_ne (inv_injective e)

/-- For Setting 7.1 the unit square holds over all theory arrows in the
untwisted family. A twist at the target breaks it on the proper inclusion. -/
theorem unit_natural_test : (rows 1).UnitNatural 0 ∧ ¬ (rows flip).UnitNatural 0 := by
  refine ⟨?_, fun h => unit_test.2 (h step)⟩
  intro x y i
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext X
  cases x <;> cases y <;> rfl

/-- The all-arrow composition law of Setting 7.1 distinguishes the same
families along the two successive coefficient changes. -/
theorem composition_natural_test :
    (rows 1).CompNatural firstChange nextChange ∧
      ¬ (rows flip).CompNatural firstChange nextChange := by
  refine ⟨?_, fun h => composition_test.2 (h step)⟩
  intro x y i
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext X
  cases x <;> cases y <;> exact (one_mul (1 : G)⁻¹).trans (mul_one _).symm

end SHIGURE.SemanticChanges.TheoryRowExamples
