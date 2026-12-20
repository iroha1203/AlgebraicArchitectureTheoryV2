import Formal.SHIGURE.Part5.Transport.LiftTorsor
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Lifts

/-! # The right action on solutions over a specified visible change

## Implementation notes

Transport the Chapter 15 action through the actual solution objects. Its
orbit map and inverse need only the base solution itself, and the difference
formula keeps the order of multiplication even for noncommutative groups.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.Lifts

open SHIGURE.Transport.Lifting
open scoped Pointwise RightActions

variable {G Q : Type*} [Group G] [Group Q]
  {r : G →* Q} {Γ : Subgroup G} {Δ : Subgroup Q} {δ : Δ}

/-- The orbit map at a given solution is bijective, without a global splitting. -/
def orbit (x : Solution r Γ δ) : kernel r Γ ≃ Solution r Γ δ :=
  (Fiber.kernelEquiv (lifts r Γ δ x)).trans (lifts r Γ δ).symm

/-- The right action is the Chapter 15 action on compatible records. -/
theorem lifts_orbit (x : Solution r Γ δ) (k : kernel r Γ) :
    lifts r Γ δ (orbit x k) = lifts r Γ δ x <• k :=
  (lifts r Γ δ).apply_symm_apply _

/-- The record of a transported solution is obtained by right multiplication. -/
theorem orbit_record (x : Solution r Γ δ) (k : kernel r Γ) :
    (orbit x k).fst.fst.as = x.fst.fst.as * k.val.val := rfl

/-- The unit does not change any of the solution data. -/
theorem orbit_one (x : Solution r Γ δ) : orbit x 1 = x := by
  apply (lifts r Γ δ).injective
  rw [lifts_orbit]
  exact one_smul _ _

/-- The second kernel element acts on the right of the first. -/
theorem orbit_mul (x : Solution r Γ δ) (k l : kernel r Γ) :
    orbit (orbit x k) l = orbit x (k * l) := by
  apply (lifts r Γ δ).injective
  rw [lifts_orbit, lifts_orbit, lifts_orbit]
  exact (mul_smul (MulOpposite.op l) (MulOpposite.op k) _).symm

/-- The right action as a mathlib action of the opposite group. -/
def action (r : G →* Q) (Γ : Subgroup G) (δ : Δ) :
    MulAction (kernel r Γ)ᵐᵒᵖ (Solution r Γ δ) where
  smul k x := orbit x k.unop
  one_smul := orbit_one
  mul_smul k l x := (orbit_mul x l.unop k.unop).symm

/-- The action is free and transitive on each nonempty fiber. -/
theorem torsor (x y : Solution r Γ δ) :
    ∃! k : kernel r Γ, orbit x k = y :=
  (Function.bijective_iff_existsUnique _).mp (orbit x).bijective y

/-- Taking the underlying compatible changes of all solutions gives the
entire left coset, even when some other visible changes cannot be lifted. -/
theorem changes_orbit (x : Solution r Γ δ) :
    Set.range (fun y : Solution r Γ δ => (lifts r Γ δ y).val) =
      (lifts r Γ δ x).val • (kernel r Γ : Set Γ) := by
  rw [← Fiber.eq_leftCoset (lifts r Γ δ x)]
  ext γ
  constructor
  · rintro ⟨y, rfl⟩
    exact (lifts r Γ δ y).property
  · intro hy
    exact ⟨(lifts r Γ δ).symm ⟨γ, hy⟩, rfl⟩

/-- Difference from a chosen base solution to another lift. -/
def difference (x y : Solution r Γ δ) : kernel r Γ := (orbit x).symm y

/-- The difference has the Chapter 15 formula in Γ. -/
theorem difference_val (x y : Solution r Γ δ) :
    (difference x y).val = (lifts r Γ δ x).val⁻¹ * (lifts r Γ δ y).val :=
  Fiber.kernelEquiv_symm_apply _ _

/-- The base solution and its difference recover the other solution with
both of its identifications. -/
theorem orbit_difference (x y : Solution r Γ δ) : orbit x (difference x y) = y :=
  (orbit x).apply_symm_apply y

/-- Changing the base lift composes differences in their right-action order. -/
theorem difference_mul (x y z : Solution r Γ δ) :
    difference x y * difference y z = difference x z := by
  apply (orbit x).injective
  rw [← orbit_mul, orbit_difference, orbit_difference, orbit_difference]

end SHIGURE.SolutionFamily.Lifts
